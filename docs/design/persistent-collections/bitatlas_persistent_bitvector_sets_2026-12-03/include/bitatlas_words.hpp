#pragma once

// BitAtlas: exact canonical dyadic blocks for immutable finite bitvectors.
// Word j contains logical bits 64*j ... 64*j+63, least significant bit first.
// Hashes select buckets only; all canonicalization tests exact tuple equality.

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <span>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace bitatlas {

using BlockId = std::uint64_t;

inline std::uint64_t mix_word(std::uint64_t x) noexcept {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

struct WordStats {
    std::uint64_t raw_words = 0;
    std::uint64_t block_probes = 0;
    std::uint64_t block_requests = 0;
    std::uint64_t new_blocks = 0;
    std::uint64_t edit_visits = 0;
    std::uint64_t word_reads = 0;
};

struct BitChange {
    std::uint64_t index;
    bool value;
};

class WordArena {
public:
    struct Vector {
        std::uint64_t length = 0;
        BlockId root = 0;
    };

private:
    struct Block {
        BlockId left = 0, right = 0;
        std::uint64_t word = 0;
        unsigned height = 0;
    };
    struct BranchKey {
        BlockId left, right;
        unsigned height;
        bool operator==(const BranchKey&) const = default;
    };
    struct LeafHash {
        std::size_t operator()(std::uint64_t x) const noexcept {
#ifdef BITATLAS_FORCE_HASH_COLLISIONS
            (void)x;
            return 0;
#else
            return static_cast<std::size_t>(mix_word(x));
#endif
        }
    };
    struct BranchHash {
        std::size_t operator()(const BranchKey& x) const noexcept {
#ifdef BITATLAS_FORCE_HASH_COLLISIONS
            (void)x;
            return 0;
#else
            return static_cast<std::size_t>(mix_word(x.left) ^
                std::rotl(mix_word(x.right), 23) ^ mix_word(x.height));
#endif
        }
    };
    struct Patch {
        std::uint64_t word_index, clear_mask, set_mask;
    };

    std::vector<Block> blocks_{{}}; // ID 0 is invalid, including for empty input.
    std::unordered_map<std::uint64_t, BlockId, LeafHash> leaves_;
    std::unordered_map<BranchKey, BlockId, BranchHash> branches_;
    std::vector<BlockId> zero_;
    mutable WordStats stats_;

    static unsigned height_for(std::uint64_t words) noexcept {
        return words <= 1 ? 0 : std::bit_width(words - 1);
    }

    BlockId leaf(std::uint64_t word) {
        ++stats_.block_requests;
        auto it = leaves_.find(word);
        if (it != leaves_.end()) return it->second;
        if (blocks_.size() == std::numeric_limits<BlockId>::max())
            throw std::length_error("BitAtlas block ID space exhausted");
        BlockId id = blocks_.size();
        auto [entry, inserted] = leaves_.emplace(word, id);
        (void)inserted;
        try { blocks_.push_back({0, 0, word, 0}); }
        catch (...) { leaves_.erase(entry); throw; }
        ++stats_.new_blocks;
        return id;
    }

    BlockId branch(unsigned height, BlockId left, BlockId right) {
        ++stats_.block_requests;
        BranchKey key{left, right, height};
        auto it = branches_.find(key);
        if (it != branches_.end()) return it->second;
        if (blocks_.size() == std::numeric_limits<BlockId>::max())
            throw std::length_error("BitAtlas block ID space exhausted");
        BlockId id = blocks_.size();
        auto [entry, inserted] = branches_.emplace(key, id);
        (void)inserted;
        try { blocks_.push_back({left, right, 0, height}); }
        catch (...) { branches_.erase(entry); throw; }
        ++stats_.new_blocks;
        return id;
    }

    void ensure_zero(unsigned height) {
        while (zero_.size() <= height) {
            unsigned next = static_cast<unsigned>(zero_.size());
            BlockId child = zero_.back();
            zero_.push_back(branch(next, child, child));
        }
    }

    static std::uint64_t normalized(std::span<const std::uint64_t> words,
                                    std::uint64_t length, std::uint64_t i) {
        std::uint64_t word = words[static_cast<std::size_t>(i)];
        unsigned rem = static_cast<unsigned>(length & 63);
        if (rem != 0 && i + 1 == words.size()) {
            word &= (std::uint64_t{1} << rem) - 1;
        }
        return word;
    }

    BlockId build(unsigned height, std::uint64_t start,
                  std::span<const std::uint64_t> words, std::uint64_t length) {
        if (start >= words.size()) return zero_[height];
        if (height == 0) {
            ++stats_.raw_words;
            return leaf(normalized(words, length, start));
        }
        std::uint64_t half = std::uint64_t{1} << (height - 1);
        auto left = build(height - 1, start, words, length);
        auto right = build(height - 1, start + half, words, length);
        return branch(height, left, right);
    }

    std::optional<BlockId> lookup(unsigned height, std::uint64_t start,
                    std::span<const std::uint64_t> words,
                    std::uint64_t length) const {
        if (start >= words.size()) return zero_[height];
        ++stats_.block_probes;
        if (height == 0) {
            ++stats_.raw_words;
            auto it = leaves_.find(normalized(words, length, start));
            if (it == leaves_.end()) return std::nullopt;
            return it->second;
        }
        std::uint64_t half = std::uint64_t{1} << (height - 1);
        auto left = lookup(height - 1, start, words, length);
        if (!left) return std::nullopt;
        auto right = lookup(height - 1, start + half, words, length);
        if (!right) return std::nullopt;
        auto it = branches_.find({*left, *right, height});
        if (it == branches_.end()) return std::nullopt;
        return it->second;
    }

    BlockId edit(BlockId root, unsigned height, std::uint64_t start,
                 std::span<const Patch> patches, std::size_t& cursor) {
        if (cursor == patches.size()) return root;
        auto end = start + (std::uint64_t{1} << height);
        if (patches[cursor].word_index >= end) return root;
        ++stats_.edit_visits;
        const auto old = blocks_[static_cast<std::size_t>(root)];
        if (height == 0) {
            const auto p = patches[cursor++];
            auto word = (old.word & ~p.clear_mask) | p.set_mask;
            if (word == old.word) return root;
            return leaf(word);
        }
        auto half = std::uint64_t{1} << (height - 1);
        auto left = edit(old.left, height - 1, start, patches, cursor);
        auto right = edit(old.right, height - 1, start + half, patches, cursor);
        if (left == old.left && right == old.right) return root;
        return branch(height, left, right);
    }

    void emit(BlockId root, unsigned height, std::uint64_t start,
              std::span<std::uint64_t> out) const {
        if (start >= out.size()) return;
        const auto n = blocks_[static_cast<std::size_t>(root)];
        if (height == 0) {
            out[static_cast<std::size_t>(start)] = n.word;
            ++stats_.word_reads;
            return;
        }
        emit(n.left, height - 1, start, out);
        emit(n.right, height - 1, start + (std::uint64_t{1} << (height - 1)), out);
    }

    void check(Vector v) const {
        if (v.root == 0 || v.root >= blocks_.size() ||
            blocks_[static_cast<std::size_t>(v.root)].height !=
                height_for(word_count(v.length))) {
            throw std::invalid_argument("invalid bitvector block root");
        }
    }

public:
    WordArena() { zero_.push_back(leaf(0)); }
    WordArena(const WordArena&) = delete;
    WordArena& operator=(const WordArena&) = delete;

    static std::uint64_t word_count(std::uint64_t length) noexcept {
        return length / 64 + (length % 64 != 0);
    }

    Vector intern(std::uint64_t length, std::span<const std::uint64_t> words) {
        if (words.size() != word_count(length))
            throw std::invalid_argument("word count does not match bit length");
        unsigned h = height_for(words.size());
        ensure_zero(h);
        return {length, build(h, 0, words, length)};
    }

    std::optional<Vector> find(std::uint64_t length,
                              std::span<const std::uint64_t> words) const {
        if (words.size() != word_count(length))
            throw std::invalid_argument("word count does not match bit length");
        unsigned h = height_for(words.size());
        if (h >= zero_.size()) return std::nullopt;
        auto root = lookup(h, 0, words, length);
        if (!root) return std::nullopt;
        return Vector{length, *root};
    }

    Vector edit_bits(Vector v, std::span<const BitChange> changes) {
        check(v);
        std::vector<Patch> patches;
        patches.reserve(changes.size());
        std::uint64_t prev = 0;
        bool first = true;
        for (const auto c : changes) {
            if (c.index >= v.length)
                throw std::out_of_range("bit edit index out of range");
            if (!first && c.index <= prev)
                throw std::invalid_argument("bit edits must be strictly increasing");
            first = false;
            prev = c.index;
            auto wi = c.index / 64;
            auto mask = std::uint64_t{1} << (c.index & 63);
            if (patches.empty() || patches.back().word_index != wi)
                patches.push_back({wi, 0, 0});
            patches.back().clear_mask |= mask;
            if (c.value) patches.back().set_mask |= mask;
        }
        if (patches.empty()) return v;
        std::size_t cursor = 0;
        auto root = edit(v.root, height_for(word_count(v.length)), 0,
                         patches, cursor);
        if (cursor != patches.size()) throw std::logic_error("unconsumed edits");
        return {v.length, root};
    }

    std::uint64_t word(Vector v, std::uint64_t index) const {
        check(v);
        if (index >= word_count(v.length))
            throw std::out_of_range("word index out of range");
        auto id = v.root;
        unsigned h = height_for(word_count(v.length));
        while (h != 0) {
            --h;
            const auto n = blocks_[static_cast<std::size_t>(id)];
            id = ((index >> h) & 1) ? n.right : n.left;
        }
        ++stats_.word_reads;
        return blocks_[static_cast<std::size_t>(id)].word;
    }

    bool bit(Vector v, std::uint64_t index) const {
        if (index >= v.length) throw std::out_of_range("bit index out of range");
        return (word(v, index / 64) >> (index & 63)) & 1;
    }

    std::vector<std::uint64_t> words(Vector v) const {
        check(v);
        std::vector<std::uint64_t> out(static_cast<std::size_t>(word_count(v.length)));
        emit(v.root, height_for(out.size()), 0, out);
        return out;
    }

    std::uint64_t block_count() const noexcept { return blocks_.size() - 1; }
    WordStats stats() const noexcept { return stats_; }
    void reset_stats() const noexcept { stats_ = {}; }
};

} // namespace bitatlas
