#ifndef PREFIXFOLD_HPP
#define PREFIXFOLD_HPP

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <limits>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

// PrefixFold: an arena-based, fully persistent set of fixed-width bitvectors.
// Bit positions are MSB first. Rounding at d retains [0,d) and zeros [d,b).
// See README.md and the paper for ownership and complexity contracts.
namespace prefixfold {

class Manager {
    using Id = std::size_t;

public:
    class Key {
        friend class Manager;
        std::shared_ptr<const std::vector<std::uint64_t>> backing;
        std::size_t width = 0;
        std::size_t cap = 0;
        Key(std::shared_ptr<const std::vector<std::uint64_t>> data,
            std::size_t bits, std::size_t retained)
            : backing(std::move(data)), width(bits), cap(retained) {}
    public:
        Key() = default;
        std::size_t bit_width() const noexcept { return width; }
        std::size_t retained_prefix() const noexcept { return cap; }
    };

    struct Counters {
        std::uint64_t trie_visits = 0;
        std::uint64_t bit_tests = 0;
        std::uint64_t key_word_comparisons = 0;
        std::uint64_t trie_nodes_created = 0;
        std::uint64_t profile_visits = 0;
        std::uint64_t profile_nodes_created = 0;
        std::uint64_t raw_words_ingested = 0;
        std::uint64_t keys_enumerated = 0;
    };

private:
    struct Edge {
        Id id = 0;
        std::size_t cap = 0;
        bool operator==(const Edge&) const = default;
    };

public:
    class Version {
        friend class Manager;
        const Manager* owner_ = nullptr;
        Edge root_{};
        Id profile_ = 0;
        std::uint64_t size_ = 0;
        Version(const Manager* owner, Edge root, Id profile, std::uint64_t size)
            : owner_(owner), root_(root), profile_(profile), size_(size) {}
    public:
        Version() = default;
        std::uint64_t size() const noexcept { return size_; }
        bool empty() const noexcept { return size_ == 0; }
        bool same_handle(const Version& other) const noexcept {
            return owner_ == other.owner_ && root_ == other.root_
                && profile_ == other.profile_;
        }
    };

    // A constant-time projected handle. Count queries do one profile rank;
    // materialize() converts it to the ordinary constant-time-count API.
    class LazyView {
        friend class Manager;
        const Manager* owner_ = nullptr;
        Edge root_{};
        Id profile_ = 0;
        LazyView(const Manager* owner, Edge root, Id profile)
            : owner_(owner), root_(root), profile_(profile) {}
    public:
        LazyView() = default;
        std::uint64_t size() const {
            if (!owner_) throw std::invalid_argument("invalid lazy view");
            return root_.id ? 1 + owner_->prefix_sum(profile_, root_.cap) : 0;
        }
    };

private:
    struct Node {
        // A split equal to width denotes a literal leaf.
        std::size_t split = 0;
        Edge left{}, right{};
        Key representative{};
    };

    struct ProfileNode {
        std::size_t depth = 0;
        std::uint64_t multiplicity = 0, total = 0;
        Id left = 0, right = 0;
        int height = 0;
        std::size_t distinct = 0, minimum = 0, maximum = 0;
    };

    struct Exposed {
        bool leaf = true;
        std::size_t split = 0;
        Edge left{}, right{};
        Key representative{};
    };

    const std::size_t width_, words_;
    // Nodes never mutate or move and are retained for this manager's lifetime.
    std::deque<Node> nodes_;
    std::deque<ProfileNode> profiles_;
    mutable Counters counters_{};

    void check(const Version& v) const {
        if (v.owner_ != this) throw std::invalid_argument("version belongs to another manager");
    }

    void check(const LazyView& v) const {
        if (v.owner_ != this) throw std::invalid_argument("view belongs to another manager");
    }

    void check(const Key& key) const {
        if (key.width != width_ || key.cap > width_ || !key.backing
            || key.backing->size() != words_)
            throw std::invalid_argument("invalid key handle or incompatible bit width");
    }

    static std::uint64_t high_mask(std::size_t bits) noexcept {
        if (bits == 0) return 0;
        if (bits >= 64) return ~std::uint64_t{0};
        return ~std::uint64_t{0} << (64 - bits);
    }

    std::uint64_t word(const Key& key, std::size_t index) const noexcept {
        const auto start = index * 64;
        if (start >= key.cap) return 0;
        return (*key.backing)[index] & high_mask(key.cap - start);
    }

    bool bit(const Key& key, std::size_t position) const noexcept {
        ++counters_.bit_tests;
        return position < key.cap
            && (((*key.backing)[position / 64] >> (63 - position % 64)) & 1U);
    }

    Key representative(Edge edge) const {
        auto key = nodes_[edge.id].representative;
        key.cap = std::min(key.cap, edge.cap);
        return key;
    }

    Exposed expose(Edge edge) const {
        ++counters_.trie_visits;
        const auto& node = nodes_[edge.id];
        auto key = node.representative;
        key.cap = std::min(key.cap, edge.cap);
        if (node.split == width_ || node.split >= edge.cap)
            return {true, width_, {}, {}, std::move(key)};
        auto left = node.left;
        auto right = node.right;
        left.cap = std::min(left.cap, edge.cap);
        right.cap = std::min(right.cap, edge.cap);
        return {false, node.split, left, right, std::move(key)};
    }

    Edge leaf(const Key& key) {
        nodes_.push_back(Node{width_, {}, {}, key});
        ++counters_.trie_nodes_created;
        return {nodes_.size() - 1, width_};
    }

    Edge branch(std::size_t split, Edge left, Edge right) {
        nodes_.push_back(Node{split, left, right, representative(left)});
        ++counters_.trie_nodes_created;
        return {nodes_.size() - 1, width_};
    }

    Key candidate(Edge edge, const Key& key) const {
        for (;;) {
            auto node = expose(edge);
            if (node.leaf) return node.representative;
            edge = bit(key, node.split) ? node.right : node.left;
        }
    }

    Edge insert_at(Edge edge, const Key& key, std::size_t difference, Edge new_leaf) {
        struct Frame { std::size_t split; Edge left, right; bool went_right; };
        std::vector<Frame> path;
        for (;;) {
            const auto node = expose(edge);
            if (node.leaf || node.split >= difference) break;
            const bool right = bit(key, node.split);
            path.push_back({node.split, node.left, node.right, right});
            edge = right ? node.right : node.left;
        }
        edge = bit(key, difference) ? branch(difference, edge, new_leaf)
                                    : branch(difference, new_leaf, edge);
        while (!path.empty()) {
            const auto p = path.back(); path.pop_back();
            edge = p.went_right ? branch(p.split, p.left, edge)
                                : branch(p.split, edge, p.right);
        }
        return edge;
    }

    int height(Id id) const noexcept { return profiles_[id].height; }
    std::uint64_t total(Id id) const noexcept { return profiles_[id].total; }

    Id profile_node(Id left, std::size_t depth, std::uint64_t count, Id right) {
        const auto sum = total(left) + count + total(right);
        profiles_.push_back(ProfileNode{
            depth, count, sum, left, right,
            1 + std::max(height(left), height(right)),
            1 + profiles_[left].distinct + profiles_[right].distinct,
            left ? profiles_[left].minimum : depth,
            right ? profiles_[right].maximum : depth});
        ++counters_.profile_nodes_created;
        return profiles_.size() - 1;
    }

    Id rebalance(Id left, std::size_t key, std::uint64_t count, Id right) {
        if (height(left) > height(right) + 1) {
            const auto a = profiles_[left];
            if (height(a.left) >= height(a.right))
                return profile_node(a.left, a.depth, a.multiplicity,
                                    profile_node(a.right, key, count, right));
            const auto b = profiles_[a.right];
            return profile_node(profile_node(a.left, a.depth, a.multiplicity, b.left),
                                b.depth, b.multiplicity,
                                profile_node(b.right, key, count, right));
        }
        if (height(right) > height(left) + 1) {
            const auto a = profiles_[right];
            if (height(a.right) >= height(a.left))
                return profile_node(profile_node(left, key, count, a.left),
                                    a.depth, a.multiplicity, a.right);
            const auto b = profiles_[a.left];
            return profile_node(profile_node(left, key, count, b.left),
                                b.depth, b.multiplicity,
                                profile_node(b.right, a.depth, a.multiplicity, a.right));
        }
        return profile_node(left, key, count, right);
    }

    Id join(Id left, std::size_t key, std::uint64_t count, Id right) {
        ++counters_.profile_visits;
        if (height(left) > height(right) + 1) {
            const auto n = profiles_[left];
            return rebalance(n.left, n.depth, n.multiplicity,
                             join(n.right, key, count, right));
        }
        if (height(right) > height(left) + 1) {
            const auto n = profiles_[right];
            return rebalance(join(left, key, count, n.left),
                             n.depth, n.multiplicity, n.right);
        }
        return profile_node(left, key, count, right);
    }

    Id erase_min(Id id) {
        ++counters_.profile_visits;
        const auto n = profiles_[id];
        if (!n.left) return n.right;
        return rebalance(erase_min(n.left), n.depth, n.multiplicity, n.right);
    }

    Id concatenate(Id left, Id right) {
        if (!left) return right;
        if (!right) return left;
        Id minimum = right;
        while (profiles_[minimum].left) {
            ++counters_.profile_visits;
            minimum = profiles_[minimum].left;
        }
        const auto n = profiles_[minimum];
        return join(left, n.depth, n.multiplicity, erase_min(right));
    }

    Id profile_add(Id id, std::size_t depth, int delta) {
        ++counters_.profile_visits;
        if (!id) {
            if (delta != 1) throw std::logic_error("negative profile multiplicity");
            return profile_node(0, depth, 1, 0);
        }
        const auto n = profiles_[id];
        if (depth == n.depth) {
            if (delta == -1 && n.multiplicity == 1) return concatenate(n.left, n.right);
            return profile_node(n.left, depth,
                delta == 1 ? n.multiplicity + 1 : n.multiplicity - 1, n.right);
        }
        if (depth < n.depth)
            return rebalance(profile_add(n.left, depth, delta), n.depth, n.multiplicity, n.right);
        return rebalance(n.left, n.depth, n.multiplicity, profile_add(n.right, depth, delta));
    }

    Id take_less(Id id, std::size_t cutoff) {
        ++counters_.profile_visits;
        if (!id || profiles_[id].minimum >= cutoff) return 0;
        const auto n = profiles_[id];
        if (n.maximum < cutoff) return id;
        if (n.depth >= cutoff) return take_less(n.left, cutoff);
        return join(n.left, n.depth, n.multiplicity, take_less(n.right, cutoff));
    }

    std::uint64_t prefix_sum(Id id, std::size_t cutoff) const {
        std::uint64_t result = 0;
        while (id) {
            ++counters_.profile_visits;
            const auto& n = profiles_[id];
            if (n.depth < cutoff) {
                result += total(n.left) + n.multiplicity;
                id = n.right;
            } else id = n.left;
        }
        return result;
    }

    std::size_t weighted_select(Id id, std::uint64_t rank) const {
        // One-based rank in the multiset of branch depths.
        while (id) {
            ++counters_.profile_visits;
            const auto& n = profiles_[id];
            if (rank <= total(n.left)) id = n.left;
            else if (rank <= total(n.left) + n.multiplicity) return n.depth;
            else { rank -= total(n.left) + n.multiplicity; id = n.right; }
        }
        throw std::logic_error("profile select outside total");
    }

    void validate_profile(Id id, std::map<std::size_t, std::uint64_t>& entries) const {
        if (!id) return;
        const auto& n = profiles_[id];
        if (!n.multiplicity || n.depth >= width_
            || std::abs(height(n.left) - height(n.right)) > 1
            || n.height != 1 + std::max(height(n.left), height(n.right))
            || n.total != total(n.left) + n.multiplicity + total(n.right)
            || n.distinct != 1 + profiles_[n.left].distinct + profiles_[n.right].distinct
            || (n.left && profiles_[n.left].maximum >= n.depth)
            || (n.right && profiles_[n.right].minimum <= n.depth)
            || n.minimum != (n.left ? profiles_[n.left].minimum : n.depth)
            || n.maximum != (n.right ? profiles_[n.right].maximum : n.depth))
            throw std::logic_error("invalid persistent AVL profile");
        validate_profile(n.left, entries);
        entries.emplace(n.depth, n.multiplicity);
        validate_profile(n.right, entries);
    }

public:
    explicit Manager(std::size_t width)
        : width_(width), words_(width / 64 + (width % 64 != 0)) {
        if (!width_) throw std::invalid_argument("bit width must be positive");
        nodes_.push_back(Node{});
        profiles_.push_back(ProfileNode{});
    }

    Manager(const Manager&) = delete;
    Manager& operator=(const Manager&) = delete;
    Manager(Manager&&) = delete;
    Manager& operator=(Manager&&) = delete;

    std::size_t width() const noexcept { return width_; }
    std::size_t word_count() const noexcept { return words_; }
    Version empty() const { return Version(this, {0, width_}, 0, 0); }
    Counters counters() const noexcept { return counters_; }
    void reset_counters() const noexcept { counters_ = {}; }
    std::size_t allocated_trie_nodes() const noexcept { return nodes_.size() - 1; }
    std::size_t allocated_profile_nodes() const noexcept { return profiles_.size() - 1; }
    std::size_t populated_depths(const Version& v) const { check(v); return profiles_[v.profile_].distinct; }

    Key from_words(std::vector<std::uint64_t> words) {
        if (words.size() != words_) throw std::invalid_argument("wrong packed word count");
        if (width_ % 64 && (words.back() & ~high_mask(width_ % 64)))
            throw std::invalid_argument("nonzero padding bits");
        counters_.raw_words_ingested += words_;
        return {std::make_shared<const std::vector<std::uint64_t>>(std::move(words)), width_, width_};
    }

    Key from_uint64(std::uint64_t value) {
        if (width_ > 64) throw std::invalid_argument("use from_words or from_hex for long keys");
        if (width_ < 64 && (value >> width_)) throw std::invalid_argument("integer exceeds bit width");
        return from_words({width_ == 64 ? value : value << (64 - width_)});
    }

    Key from_hex(std::string value) {
        if (value.size() >= 2 && value[0] == '0' && (value[1] == 'x' || value[1] == 'X'))
            value.erase(0, 2);
        if (value.empty()) throw std::invalid_argument("empty hexadecimal key");
        std::vector<std::uint64_t> words(words_, 0);
        for (std::size_t i = 0; i < value.size(); ++i) {
            const char c = value[value.size() - 1 - i];
            unsigned digit;
            if (c >= '0' && c <= '9') digit = static_cast<unsigned>(c - '0');
            else if (c >= 'a' && c <= 'f') digit = static_cast<unsigned>(c - 'a' + 10);
            else if (c >= 'A' && c <= 'F') digit = static_cast<unsigned>(c - 'A' + 10);
            else throw std::invalid_argument("invalid hexadecimal digit");
            if (i > std::numeric_limits<std::size_t>::max() / 4)
                throw std::invalid_argument("hexadecimal key too long");
            for (unsigned j = 0; j < 4; ++j) {
                if (!(digit & (1U << j))) continue;
                const auto offset = i * 4 + j;
                if (offset >= width_) throw std::invalid_argument("hexadecimal key exceeds width");
                const auto position = width_ - 1 - offset;
                words[position / 64] |= std::uint64_t{1} << (63 - position % 64);
            }
        }
        return from_words(std::move(words));
    }

    Key round_key(const Key& key, std::size_t depth) const {
        check(key);
        if (depth > width_) throw std::out_of_range("rounding depth exceeds bit width");
        auto result = key;
        result.cap = std::min(result.cap, depth);
        return result;
    }

    std::vector<std::uint64_t> to_words(const Key& key) const {
        check(key);
        std::vector<std::uint64_t> result(words_);
        for (std::size_t i = 0; i < words_; ++i) result[i] = word(key, i);
        return result;
    }

    std::string to_hex(const Key& key) const {
        check(key);
        const auto digits = width_ / 4 + (width_ % 4 != 0);
        std::string result(digits, '0');
        constexpr char alphabet[] = "0123456789abcdef";
        for (std::size_t i = 0; i < digits; ++i) {
            unsigned digit = 0;
            for (unsigned j = 0; j < 4; ++j) {
                const auto offset = i * 4 + j;
                if (offset < width_ && bit(key, width_ - 1 - offset)) digit |= 1U << j;
            }
            result[digits - 1 - i] = alphabet[digit];
        }
        return result;
    }

    std::size_t first_difference(const Key& a, const Key& b) const {
        check(a); check(b);
        if (a.backing == b.backing && a.cap == b.cap) return width_;
        const auto length = std::max(a.cap, b.cap);
        const auto count = length / 64 + (length % 64 != 0);
        for (std::size_t i = 0; i < count; ++i) {
            ++counters_.key_word_comparisons;
            const auto difference = word(a, i) ^ word(b, i);
            if (difference) return i * 64 + std::countl_zero(difference);
        }
        return width_;
    }

    bool contains(const Version& v, const Key& key) const {
        check(v); check(key);
        return v.root_.id && first_difference(candidate(v.root_, key), key) == width_;
    }

    Version add(const Version& v, const Key& key) {
        check(v); check(key);
        if (!v.root_.id) return Version(this, leaf(key), 0, 1);
        const auto difference = first_difference(candidate(v.root_, key), key);
        if (difference == width_) return v;
        if (v.size_ == std::numeric_limits<std::uint64_t>::max())
            throw std::overflow_error("set cardinality overflow");
        const auto new_leaf = leaf(key);
        const auto root = insert_at(v.root_, key, difference, new_leaf);
        const auto profile = profile_add(v.profile_, difference, 1);
        return Version(this, root, profile, v.size_ + 1);
    }

    Version remove(const Version& v, const Key& key) {
        check(v); check(key);
        if (!v.root_.id) return v;
        struct Frame { std::size_t split; Edge left, right; bool went_right; };
        std::vector<Frame> path;
        Edge edge = v.root_;
        for (;;) {
            const auto node = expose(edge);
            if (node.leaf) {
                if (first_difference(node.representative, key) != width_) return v;
                break;
            }
            const bool right = bit(key, node.split);
            path.push_back({node.split, node.left, node.right, right});
            edge = right ? node.right : node.left;
        }
        if (path.empty()) return empty();
        const auto parent = path.back();
        path.pop_back();
        edge = parent.went_right ? parent.left : parent.right;
        while (!path.empty()) {
            const auto p = path.back(); path.pop_back();
            edge = p.went_right ? branch(p.split, p.left, edge)
                                : branch(p.split, edge, p.right);
        }
        return Version(this, edge, profile_add(v.profile_, parent.split, -1), v.size_ - 1);
    }

    Version round(const Version& v, std::size_t depth) {
        check(v);
        if (depth > width_) throw std::out_of_range("rounding depth exceeds bit width");
        if (!v.root_.id || depth >= v.root_.cap) return v;
        auto root = v.root_;
        root.cap = depth;
        const auto profile = take_less(v.profile_, depth);
        return Version(this, root, profile, 1 + total(profile));
    }

    LazyView lazy_round(const Version& v, std::size_t depth) const {
        check(v);
        if (depth > width_) throw std::out_of_range("rounding depth exceeds bit width");
        auto root = v.root_; root.cap = std::min(root.cap, depth);
        return LazyView(this, root, v.profile_);
    }

    LazyView lazy_round(const LazyView& v, std::size_t depth) const {
        check(v);
        if (depth > width_) throw std::out_of_range("rounding depth exceeds bit width");
        auto root = v.root_; root.cap = std::min(root.cap, depth);
        return LazyView(this, root, v.profile_);
    }

    Version materialize(const LazyView& v) {
        check(v);
        if (!v.root_.id) return empty();
        const auto profile = take_less(v.profile_, v.root_.cap);
        return Version(this, v.root_, profile, 1 + total(profile));
    }

    bool contains(const LazyView& v, const Key& key) const {
        check(v); check(key);
        return v.root_.id && first_difference(candidate(v.root_, key), key) == width_;
    }

    std::uint64_t distinct_prefixes(const Version& v, std::size_t depth) const {
        check(v);
        if (depth > width_) throw std::out_of_range("prefix depth exceeds bit width");
        return v.root_.id ? 1 + prefix_sum(v.profile_, depth) : 0;
    }

    std::size_t prefix_for_count(const Version& v, std::uint64_t count) const {
        check(v);
        if (!count || count > v.size_) throw std::out_of_range("requested prefix count outside set size");
        return count == 1 ? 0 : weighted_select(v.profile_, count - 1) + 1;
    }

    std::size_t depth_for_budget(const Version& v, std::uint64_t budget) const {
        check(v);
        if (!budget && v.size_) throw std::out_of_range("nonempty set cannot fit zero prefixes");
        if (budget >= v.size_) return width_;
        return weighted_select(v.profile_, budget);
    }

    Version coarsen_to_budget(const Version& v, std::uint64_t budget) {
        return round(v, depth_for_budget(v, budget));
    }

    std::vector<Key> enumerate(const Version& v) const {
        check(v);
        std::vector<Key> result;
        if (!v.root_.id) return result;
        std::vector<Edge> stack{v.root_};
        while (!stack.empty()) {
            const auto edge = stack.back(); stack.pop_back();
            const auto node = expose(edge);
            if (node.leaf) { result.push_back(node.representative); ++counters_.keys_enumerated; }
            else { stack.push_back(node.right); stack.push_back(node.left); }
        }
        return result;
    }

    // Correct reference fallbacks, NOT merge-optimal algorithms.
    Version set_union(const Version& a, const Version& b) {
        check(a); check(b);
        auto out = a.size() >= b.size() ? a : b;
        for (const auto& key : enumerate(a.size() >= b.size() ? b : a)) out = add(out, key);
        return out;
    }

    Version intersection(const Version& a, const Version& b) {
        check(a); check(b);
        auto out = empty();
        const auto& small = a.size() <= b.size() ? a : b;
        const auto& large = a.size() <= b.size() ? b : a;
        for (const auto& key : enumerate(small)) if (contains(large, key)) out = add(out, key);
        return out;
    }

    Version difference(const Version& a, const Version& b) {
        check(a); check(b);
        auto out = a;
        for (const auto& key : enumerate(b)) out = remove(out, key);
        return out;
    }

    Version symmetric_difference(const Version& a, const Version& b) {
        check(a); check(b);
        auto out = a;
        for (const auto& key : enumerate(b))
            out = contains(out, key) ? remove(out, key) : add(out, key);
        return out;
    }

    // Expensive structural audit for tests. It preserves instrumentation counters.
    void validate(const Version& v) const {
        check(v);
        const auto saved = counters_;
        try {
            std::map<std::size_t, std::uint64_t> actual, profile;
            std::vector<Edge> stack;
            if (v.root_.id) stack.push_back(v.root_);
            std::uint64_t leaves = 0;
            while (!stack.empty()) {
                const auto edge = stack.back(); stack.pop_back();
                const auto n = expose(edge);
                if (n.leaf) { ++leaves; continue; }
                ++actual[n.split];
                const auto left = representative(n.left), right = representative(n.right);
                if (first_difference(left, right) != n.split || bit(left, n.split)
                    || !bit(right, n.split)) throw std::logic_error("invalid visible Patricia split");
                const auto l = expose(n.left), r = expose(n.right);
                if ((!l.leaf && l.split <= n.split) || (!r.leaf && r.split <= n.split))
                    throw std::logic_error("nonincreasing Patricia split");
                stack.push_back(n.left); stack.push_back(n.right);
            }
            validate_profile(v.profile_, profile);
            if (actual != profile || leaves != v.size_
                || v.size_ != (v.root_.id ? total(v.profile_) + 1 : 0))
                throw std::logic_error("trie/profile/cardinality disagree");
            const auto keys = enumerate(v);
            for (std::size_t i = 1; i < keys.size(); ++i) {
                const auto d = first_difference(keys[i - 1], keys[i]);
                if (d == width_ || bit(keys[i - 1], d) || !bit(keys[i], d))
                    throw std::logic_error("enumeration is not strictly increasing");
            }
        } catch (...) { counters_ = saved; throw; }
        counters_ = saved;
    }
};

} // namespace prefixfold

#endif
