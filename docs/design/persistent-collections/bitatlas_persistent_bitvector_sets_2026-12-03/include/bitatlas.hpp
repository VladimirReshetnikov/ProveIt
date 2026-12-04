#pragma once

#include "bitatlas_set.hpp"
#include "bitatlas_words.hpp"
#include <optional>
#include <string>
#include <string_view>

namespace bitatlas {

// An arena is an ownership domain, not one logical set. It must outlive handles.
// All methods require external synchronization when the arena is shared by threads.
// Roots and bitvector contents are immutable; canonical tables retain all entries.
class BitAtlas {
public:
    class Bits {
        friend class BitAtlas;
        const BitAtlas* owner_ = nullptr;
        AtomId id_ = 0;
        Bits(const BitAtlas* a, AtomId i) : owner_(a), id_(i) {}
    public:
        Bits() = default;
    };
    class Set {
        friend class BitAtlas;
        const BitAtlas* owner_ = nullptr;
        SetId id_ = 0;
        Set(const BitAtlas* a, SetId i) : owner_(a), id_(i) {}
    public:
        Set() = default;
    };
    struct Stats {
        WordStats words;
        SetArena::Stats sets;
        std::uint64_t atom_requests = 0;
        std::uint64_t new_atoms = 0;
    };

private:
    struct AtomKey {
        std::uint64_t length;
        BlockId root;
        bool operator==(const AtomKey&) const = default;
    };
    struct AtomHash {
        std::size_t operator()(const AtomKey& k) const noexcept {
#ifdef BITATLAS_FORCE_HASH_COLLISIONS
            (void)k;
            return 0;
#else
            return static_cast<std::size_t>(mix_word(k.length) ^
                                           std::rotl(mix_word(k.root), 19));
#endif
        }
    };
    SetArena sets_;
    WordArena words_;
    std::vector<WordArena::Vector> atoms_{{}};
    std::unordered_map<AtomKey, AtomId, AtomHash> atoms_by_key_;
    std::uint64_t atom_requests_ = 0, new_atoms_ = 0;

    void check(Bits x) const {
        if (x.owner_ != this || x.id_ == 0 || x.id_ >= atoms_.size())
            throw std::invalid_argument("bitvector handle belongs to a different arena");
    }
    void check(Set s) const {
        if (s.owner_ != this || s.id_ > sets_.node_count())
            throw std::invalid_argument("set handle belongs to a different arena");
    }
    Bits admit(WordArena::Vector v) {
        ++atom_requests_;
        AtomKey key{v.length, v.root};
        if (auto it = atoms_by_key_.find(key); it != atoms_by_key_.end())
            return Bits(this, it->second);
        // Reserve before registering a priority, so an allocation failure does
        // not desynchronize the atom table and the set arena's ID sequence.
        if (atoms_.size() == atoms_.capacity())
            atoms_.reserve(std::max<std::size_t>(2, atoms_.capacity() * 2));
        auto [entry, inserted] = atoms_by_key_.emplace(key, 0);
        (void)inserted;
        AtomId id;
        try { id = sets_.add_atom(); }
        catch (...) { atoms_by_key_.erase(entry); throw; }
        atoms_.push_back(v);
        entry->second = id;
        ++new_atoms_;
        return Bits(this, id);
    }

public:
    explicit BitAtlas(std::uint64_t seed_a = 0x243f6a8885a308d3ULL,
                      std::uint64_t seed_b = 0x13198a2e03707344ULL)
        : sets_(seed_a, seed_b) {}
    BitAtlas(const BitAtlas&) = delete;
    BitAtlas& operator=(const BitAtlas&) = delete;
    BitAtlas(BitAtlas&&) = delete;
    BitAtlas& operator=(BitAtlas&&) = delete;

    Bits intern_words(std::uint64_t length,
                      std::span<const std::uint64_t> words) {
        return admit(words_.intern(length, words));
    }

    // Convenience ASCII API, necessarily O(length) character work.
    Bits intern_bits(std::string_view bits) {
        std::vector<std::uint64_t> packed(
            static_cast<std::size_t>(WordArena::word_count(bits.size())), 0);
        for (std::size_t i = 0; i < bits.size(); ++i) {
            if (bits[i] == '1') packed[i / 64] |= std::uint64_t{1} << (i & 63);
            else if (bits[i] != '0')
                throw std::invalid_argument("bit string contains a non-binary character");
        }
        return intern_words(bits.size(), packed);
    }

    // A raw-key probe does not register absent keys or create persistent nodes.
    std::optional<Bits> find_words(std::uint64_t length,
                                 std::span<const std::uint64_t> words) const {
        auto v = words_.find(length, words);
        if (!v) return std::nullopt;
        auto it = atoms_by_key_.find({v->length, v->root});
        if (it == atoms_by_key_.end()) return std::nullopt;
        return Bits(this, it->second);
    }

    std::uint64_t length(Bits x) const { check(x); return atoms_[x.id_].length; }
    bool equal(Bits x, Bits y) const { check(x); check(y); return x.id_ == y.id_; }
    bool bit(Bits x, std::uint64_t index) const {
        check(x); return words_.bit(atoms_[x.id_], index);
    }
    std::vector<std::uint64_t> export_words(Bits x) const {
        check(x); return words_.words(atoms_[x.id_]);
    }
    std::string to_bits(Bits x) const {
        check(x);
        auto packed = export_words(x);
        std::string out(static_cast<std::size_t>(length(x)), '0');
        for (std::size_t i = 0; i < out.size(); ++i)
            if ((packed[i / 64] >> (i & 63)) & 1) out[i] = '1';
        return out;
    }
    Bits edit_bits(Bits x, std::span<const BitChange> changes) {
        check(x);
        return admit(words_.edit_bits(atoms_[x.id_], changes));
    }
    Bits with_bit(Bits x, std::uint64_t index, bool value) {
        const BitChange change{index, value};
        return edit_bits(x, std::span<const BitChange>(&change, 1));
    }
    Bits flip_bit(Bits x, std::uint64_t index) {
        return with_bit(x, index, !bit(x, index));
    }

    Set empty_set() const { return Set(this, 0); }
    std::uint64_t size(Set s) const { check(s); return sets_.cardinality(s.id_); }
    bool empty(Set s) const { return size(s) == 0; }
    bool equal(Set a, Set b) const { check(a); check(b); return a.id_ == b.id_; }
    bool contains(Set s, Bits x) const {
        check(s); check(x); return sets_.contains(s.id_, x.id_);
    }
    bool contains_words(Set s, std::uint64_t length,
                        std::span<const std::uint64_t> words) const {
        check(s);
        auto x = find_words(length, words);
        return x && contains(s, *x);
    }
    Set insert(Set s, Bits x) {
        check(s); check(x); return Set(this, sets_.insert(s.id_, x.id_));
    }
    Set erase(Set s, Bits x) {
        check(s); check(x); return Set(this, sets_.erase(s.id_, x.id_));
    }
    Set unite(Set a, Set b) {
        check(a); check(b); return Set(this, sets_.unite(a.id_, b.id_));
    }
    Set intersect(Set a, Set b) {
        check(a); check(b); return Set(this, sets_.intersect(a.id_, b.id_));
    }
    Set difference(Set a, Set b) {
        check(a); check(b); return Set(this, sets_.difference(a.id_, b.id_));
    }
    Set symmetric_difference(Set a, Set b) {
        check(a); check(b); return Set(this, sets_.symmetric_difference(a.id_, b.id_));
    }
    bool subset(Set a, Set b) {
        check(a); check(b); return sets_.subset(a.id_, b.id_);
    }
    bool disjoint(Set a, Set b) {
        check(a); check(b); return sets_.disjoint(a.id_, b.id_);
    }
    std::vector<Bits> elements(Set s) const {
        check(s);
        auto ids = sets_.elements(s.id_);
        std::vector<Bits> out;
        out.reserve(ids.size());
        for (auto id : ids) out.push_back(Bits(this, id));
        return out;
    }

    // Replacement has SET semantics: if replacement already occurs, the two
    // members coalesce. The old member must occur; otherwise an exception is raised.
    Set replace(Set s, Bits old, Bits replacement) {
        check(s); check(old); check(replacement);
        if (!contains(s, old)) throw std::invalid_argument("old member is absent");
        if (old.id_ == replacement.id_) return s;
        return Set(this, sets_.insert(sets_.erase(s.id_, old.id_), replacement.id_));
    }
    Set edit_member(Set s, Bits old, std::span<const BitChange> changes) {
        check(s); check(old);
        if (!contains(s, old)) throw std::invalid_argument("old member is absent");
        auto replacement = edit_bits(old, changes);
        if (old.id_ == replacement.id_) return s;
        return Set(this, sets_.insert(sets_.erase(s.id_, old.id_), replacement.id_));
    }

    bool validate(Set s) const { check(s); return sets_.validate(s.id_); }
    Stats stats() const { return {words_.stats(), sets_.stats(), atom_requests_, new_atoms_}; }
    void reset_stats() {
        words_.reset_stats(); sets_.reset_stats(); atom_requests_ = new_atoms_ = 0;
    }
    std::uint64_t block_count() const { return words_.block_count(); }
    std::uint64_t atom_count() const { return atoms_.size() - 1; }
    std::uint64_t set_node_count() const { return sets_.node_count(); }
    AtomId atom_id(Bits x) const { check(x); return x.id_; }
    SetId root_id(Set s) const { check(s); return s.id_; }
};

} // namespace bitatlas
