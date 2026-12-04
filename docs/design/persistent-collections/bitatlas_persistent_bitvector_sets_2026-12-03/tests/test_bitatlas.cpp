#include "bitatlas.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <map>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using bitatlas::BitAtlas;
using bitatlas::BitChange;
using StringSet = std::set<std::string>;

static std::uint64_t assertions = 0, algebra_cases = 0, branching_operations = 0;
static std::uint64_t exact_path_checks = 0;

static void require(bool value, const std::string& message) {
    ++assertions;
    if (!value) throw std::runtime_error(message);
}

template <class E, class F> static void throws(F f, const std::string& message) {
    bool caught = false;
    try { f(); } catch (const E&) { caught = true; }
    require(caught, message);
}

static auto counts(const BitAtlas& a) {
    return std::tuple{a.block_count(), a.atom_count(), a.set_node_count()};
}

static std::vector<std::uint64_t> pack(const std::string& s) {
    std::vector<std::uint64_t> words((s.size() + 63) / 64, 0);
    for (std::size_t i = 0; i < s.size(); ++i)
        if (s[i] == '1') words[i / 64] |= std::uint64_t{1} << (i & 63);
    return words;
}

static void check_bits(const BitAtlas& a, BitAtlas::Bits x, const std::string& text) {
    require(a.length(x) == text.size(), "bit length mismatch");
    require(a.to_bits(x) == text, "bit content mismatch");
    require(a.export_words(x) == pack(text), "packed export mismatch");
}

static StringSet unpack(const BitAtlas& a, BitAtlas::Set s) {
    StringSet result;
    for (const auto x : a.elements(s)) result.insert(a.to_bits(x));
    return result;
}

static void check_set(const BitAtlas& a, BitAtlas::Set s, const StringSet& model) {
    require(a.validate(s), "set treap invariant failure");
    require(a.size(s) == model.size(), "set cardinality mismatch");
    require(unpack(a, s) == model, "set membership mismatch");
}

static StringSet model_combine(const StringSet& a, const StringSet& b, int op) {
    StringSet result;
    const auto out = std::inserter(result, result.end());
    switch (op) {
    case 0: std::set_union(a.begin(), a.end(), b.begin(), b.end(), out); break;
    case 1: std::set_intersection(a.begin(), a.end(), b.begin(), b.end(), out); break;
    case 2: std::set_difference(a.begin(), a.end(), b.begin(), b.end(), out); break;
    case 3: std::set_symmetric_difference(a.begin(), a.end(), b.begin(), b.end(), out); break;
    default: throw std::runtime_error("invalid model operation");
    }
    return result;
}

static BitAtlas::Set combine(BitAtlas& a, BitAtlas::Set x, BitAtlas::Set y, int op) {
    ++algebra_cases;
    switch (op) {
    case 0: return a.unite(x, y);
    case 1: return a.intersect(x, y);
    case 2: return a.difference(x, y);
    case 3: return a.symmetric_difference(x, y);
    default: throw std::runtime_error("invalid set operation");
    }
}

static void require_no_key_work(const BitAtlas::Stats& s) {
    require(s.words.raw_words == 0 && s.words.word_reads == 0 &&
            s.words.block_probes == 0 && s.words.block_requests == 0 &&
            s.words.edit_visits == 0 && s.words.new_blocks == 0 &&
            s.atom_requests == 0 && s.new_atoms == 0,
            "handle set operation touched key payload");
}

static void keys_and_boundaries() {
    BitAtlas a(1, 2);
    const auto epsilon = a.intern_bits("");
    const auto zero = a.intern_bits("0");
    const auto zero_zero = a.intern_bits("00");
    require(!a.equal(epsilon, zero) && !a.equal(zero, zero_zero) &&
            !a.equal(epsilon, zero_zero), "terminating length was lost");
    auto three = a.insert(a.insert(a.insert(a.empty_set(), epsilon), zero), zero_zero);
    check_set(a, three, {"", "0", "00"});
    const auto absent = a.intern_bits("1");
    require(!a.contains(three, absent), "prefix false positive");

    // Every binary string through length eight, including all proper prefixes.
    for (unsigned length = 0; length <= 8; ++length) {
        for (unsigned value = 0; value < (1u << length); ++value) {
            std::string text(length, '0');
            for (unsigned j = 0; j < length; ++j) if ((value >> j) & 1) text[j] = '1';
            const auto x = a.intern_bits(text);
            check_bits(a, x, text);
            require(a.equal(x, a.intern_words(length, pack(text))), "ASCII/packed identity mismatch");
            for (unsigned j = 0; j < length; ++j) {
                require(a.bit(x, j) == (text[j] == '1'), "single bit mismatch");
                auto changed_text = text;
                changed_text[j] = changed_text[j] == '1' ? '0' : '1';
                const auto y = a.flip_bit(x, j);
                check_bits(a, y, changed_text);
                a.reset_stats();
                const auto back = a.flip_bit(y, j);
                require(a.equal(back, x), "flipback did not restore canonical atom");
                require(a.stats().new_atoms == 0 && a.stats().words.new_blocks == 0,
                        "flipback allocated an already-known canonical key");
                require(a.equal(x, a.with_bit(x, j, text[j] == '1')), "no-op bit edit changed atom");
            }
        }
    }

    for (const std::uint64_t length : {1ULL, 63ULL, 64ULL, 65ULL, 127ULL,
                                     128ULL, 129ULL, 1023ULL, 1024ULL, 1025ULL}) {
        std::string text(static_cast<std::size_t>(length), '0');
        for (std::size_t i = 0; i < text.size(); ++i) if ((i * 17 + 3) % 7 < 3) text[i] = '1';
        const auto words = pack(text);
        a.reset_stats();
        const auto x = a.intern_words(length, words);
        require(a.stats().words.raw_words == words.size(), "raw input word counter not exact");
        check_bits(a, x, text);
        auto dirty = words;
        if (length % 64) dirty.back() |= ~((std::uint64_t{1} << (length % 64)) - 1);
        const auto before = counts(a);
        require(a.equal(x, a.intern_words(length, dirty)), "unused high padding changed key");
        require(counts(a) == before, "padding-equivalent import grew persistent storage");
        const auto found = a.find_words(length, dirty);
        require(found && a.equal(*found, x), "raw find failed on ignored padding");
        for (std::size_t i = 0; i < text.size(); ++i)
            require(a.bit(x, i) == (text[i] == '1'), "boundary length bit mismatch");
        throws<std::out_of_range>([&]{ (void)a.bit(x, length); }, "end bit index accepted");
        throws<std::out_of_range>([&]{ (void)a.flip_bit(x, length); }, "end flip index accepted");
    }

    BitAtlas probe;
    const auto full_zero = probe.intern_words(64, std::array<std::uint64_t, 1>{0});
    auto probe_set = probe.insert(probe.empty_set(), full_zero);
    const auto before = counts(probe);
    require(!probe.find_words(63, std::array<std::uint64_t, 1>{0}),
            "unregistered length was treated as present");
    require(!probe.find_words(64, std::array<std::uint64_t, 1>{123456789}),
            "unregistered word was treated as present");
    require(!probe.find_words(129, std::array<std::uint64_t, 3>{0, 0, 0}),
            "unbuilt height was treated as present");
    require(!probe.contains_words(probe_set, 63, std::array<std::uint64_t, 1>{0}),
            "raw set probe ignored key length");
    require(counts(probe) == before, "absent raw probes allocated persistent storage");
    throws<std::invalid_argument>([&]{ (void)probe.intern_words(65, std::array<std::uint64_t, 1>{0}); },
                                  "short packed input accepted");
    throws<std::invalid_argument>([&]{ (void)probe.find_words(0, std::array<std::uint64_t, 1>{0}); },
                                  "extra packed input accepted");
    throws<std::invalid_argument>([&]{ (void)probe.intern_bits("10x01"); }, "non-binary input accepted");
    require(counts(probe) == before, "invalid imports changed persistent storage");
}

static void edits_and_ownership() {
    BitAtlas a;
    const auto x = a.intern_bits("010");
    const auto y = a.intern_bits("110");
    const auto z = a.intern_bits("111");
    const auto old = a.insert(a.insert(a.empty_set(), x), y);
    const std::array<BitChange, 1> change{{{0, true}}};
    const auto coalesced = a.edit_member(old, x, change);
    check_set(a, old, {"010", "110"});
    check_set(a, coalesced, {"110"});
    require(a.equal(coalesced, a.replace(old, x, y)), "replacement coalescing differs from edit");
    require(a.equal(old, a.replace(old, x, x)), "identity replacement changed root");
    require(a.equal(old, a.edit_member(old, x, {})), "empty member edit changed root");
    a.reset_stats();
    require(a.equal(x, a.edit_bits(x, {})), "empty key edit changed atom");
    require(a.stats().words.edit_visits == 0 && a.stats().words.new_blocks == 0,
            "empty edit traversed key blocks");
    const auto before = counts(a);
    throws<std::invalid_argument>([&]{ (void)a.replace(old, z, x); }, "absent old member replaced");
    throws<std::invalid_argument>([&]{ (void)a.edit_member(old, z, {}); }, "absent old member edited");
    const std::array<BitChange, 2> descending{{{2, true}, {0, true}}};
    const std::array<BitChange, 2> duplicate{{{1, false}, {1, true}}};
    const std::array<BitChange, 2> out_of_range{{{0, true}, {3, false}}};
    throws<std::invalid_argument>([&]{ (void)a.edit_bits(x, descending); }, "unsorted edits accepted");
    throws<std::invalid_argument>([&]{ (void)a.edit_bits(x, duplicate); }, "duplicate edits accepted");
    throws<std::out_of_range>([&]{ (void)a.edit_bits(x, out_of_range); }, "out-of-range edits accepted");
    require(counts(a) == before, "invalid edits changed persistent storage");
    const auto epsilon = a.intern_bits("");
    throws<std::out_of_range>([&]{ (void)a.with_bit(epsilon, 0, true); }, "empty vector edited at zero");

    BitAtlas foreign;
    const auto fx = foreign.intern_bits("010");
    const auto fs = foreign.insert(foreign.empty_set(), fx);
    throws<std::invalid_argument>([&]{ (void)a.equal(x, fx); }, "foreign bit equality accepted");
    throws<std::invalid_argument>([&]{ (void)a.insert(old, fx); }, "foreign atom inserted");
    throws<std::invalid_argument>([&]{ (void)a.contains(old, fx); }, "foreign atom queried");
    throws<std::invalid_argument>([&]{ (void)a.unite(old, fs); }, "foreign set merged");
    throws<std::invalid_argument>([&]{ (void)a.intersect(a.empty_set(), fs); },
                                  "empty shortcut accepted foreign set");
    throws<std::invalid_argument>([&]{ (void)a.edit_member(fs, x, change); }, "foreign set edited");
    throws<std::invalid_argument>([&]{ (void)a.length(BitAtlas::Bits{}); }, "default atom accepted");
    throws<std::invalid_argument>([&]{ (void)a.size(BitAtlas::Set{}); }, "default set accepted");
    check_set(a, old, {"010", "110"});
    check_set(foreign, fs, {"010"});
}

static void batch_path_counters() {
    for (const std::uint64_t word_count : {1ULL, 2ULL, 3ULL, 4ULL, 5ULL, 17ULL, 32ULL, 65ULL}) {
        BitAtlas a;
        const std::uint64_t length = word_count * 64 - 7;
        const auto x = a.intern_words(length, std::vector<std::uint64_t>(word_count, 0));
        std::vector<BitChange> edits;
        std::set<std::uint64_t> touched;
        for (std::uint64_t wi = 0; wi < word_count; ++wi) {
            if (wi == 0 || wi == word_count - 1 || wi % 5 == 1) {
                edits.push_back({wi * 64, true});
                edits.push_back({wi * 64 + 3, true});
                touched.insert(wi);
            }
        }
        const unsigned height = word_count <= 1 ? 0 : std::bit_width(word_count - 1);
        std::set<std::pair<unsigned, std::uint64_t>> path_union;
        for (const auto wi : touched)
            for (unsigned h = 0; h <= height; ++h) path_union.insert({h, wi >> h});
        a.reset_stats();
        const auto changed = a.edit_bits(x, edits);
        const auto stats = a.stats();
        require(stats.words.edit_visits == path_union.size(), "batch did not visit exact path union");
        require(stats.words.block_requests == path_union.size(), "batch changed block requests not exact");
        require(stats.words.new_blocks <= path_union.size(), "batch allocated beyond path union");
        require(stats.words.raw_words == 0 && stats.words.word_reads == 0,
                "batch edit scanned exported/raw payload");
        std::string expected(length, '0');
        for (const auto edit : edits) expected[edit.index] = '1';
        check_bits(a, changed, expected);
        check_bits(a, x, std::string(length, '0'));
        for (auto& edit : edits) edit.value = false;
        a.reset_stats();
        const auto back = a.edit_bits(changed, edits);
        require(a.equal(back, x), "batch restoration lost canonical identity");
        require(a.stats().words.new_blocks == 0 && a.stats().new_atoms == 0,
                "batch restoration allocated existing blocks/atom");
        require(a.stats().words.edit_visits == path_union.size(), "restoration path counter differs");
        a.reset_stats();
        const auto noop = a.edit_bits(x, edits);
        require(a.equal(noop, x), "no-op batch changed atom");
        require(a.stats().words.edit_visits == path_union.size() && a.stats().words.block_requests == 0,
                "no-op batch rebuilt blocks");
        ++exact_path_checks;
    }
}

static void exhaustive_sets() {
    BitAtlas a(77, 91);
    const std::array<std::string, 7> strings{"", "0", "1", "00", "01", "10", "11"};
    std::vector<BitAtlas::Bits> atoms;
    for (const auto& text : strings) atoms.push_back(a.intern_bits(text));
    std::vector<BitAtlas::Set> roots(128, a.empty_set());
    std::vector<StringSet> models(128);
    for (unsigned mask = 0; mask < 128; ++mask) {
        for (unsigned bit = 0; bit < 7; ++bit) if (mask & (1u << bit)) {
            roots[mask] = a.insert(roots[mask], atoms[bit]);
            models[mask].insert(strings[bit]);
        }
        auto backwards = a.empty_set();
        for (unsigned bit = 7; bit-- > 0;) if (mask & (1u << bit))
            backwards = a.insert(backwards, a.intern_words(strings[bit].size(), pack(strings[bit])));
        require(a.equal(backwards, roots[mask]), "independent mixed-length build identity mismatch");
    }
    for (unsigned x = 0; x < 128; ++x) for (unsigned y = 0; y < 128; ++y) {
        const std::array<unsigned, 4> masks{x | y, x & y, x & ~y, x ^ y};
        for (int op = 0; op < 4; ++op) {
            a.reset_stats();
            const auto result = combine(a, roots[x], roots[y], op);
            require_no_key_work(a.stats());
            require(a.equal(result, roots[masks[op]]), "exhaustive mixed-length algebra identity mismatch");
            check_set(a, result, model_combine(models[x], models[y], op));
        }
        a.reset_stats();
        require(a.subset(roots[x], roots[y]) == ((x & ~y) == 0), "exhaustive subset mismatch");
        require(a.disjoint(roots[x], roots[y]) == ((x & y) == 0), "exhaustive disjoint mismatch");
        require_no_key_work(a.stats());
    }
}

static void branching(std::uint64_t seed_a, std::uint64_t seed_b) {
    BitAtlas a(seed_a, seed_b);
    std::mt19937_64 rng(seed_a ^ (seed_b << 1));
    std::map<std::string, BitAtlas::Bits> registry;
    std::vector<std::string> keys;
    const auto admit = [&](const std::string& s) {
        const auto handle = a.intern_words(s.size(), pack(s));
        if (!registry.contains(s)) { registry.emplace(s, handle); keys.push_back(s); }
        else require(a.equal(handle, registry.at(s)), "random raw reimport changed atom");
        return handle;
    };
    const std::array<std::size_t, 16> lengths{0, 1, 2, 3, 31, 63, 64, 65,
                                            127, 128, 129, 191, 192, 193, 257, 511};
    for (unsigned i = 0; i < 96; ++i) {
        std::string text(lengths[i % lengths.size()], '0');
        for (auto& bit : text) if (rng() & 1) bit = '1';
        (void)admit(text);
    }
    std::vector<BitAtlas::Set> versions{a.empty_set()};
    std::vector<StringSet> models{StringSet{}};
#ifdef BITATLAS_FORCE_HASH_COLLISIONS
    constexpr unsigned steps = 400;
#else
    constexpr unsigned steps = 4000;
#endif
    for (unsigned step = 0; step < steps; ++step) {
        const auto i = static_cast<std::size_t>(rng() % versions.size());
        const auto j = static_cast<std::size_t>(rng() % versions.size());
        const std::string text = keys[static_cast<std::size_t>(rng() % keys.size())];
        const auto atom = registry.at(text);
        const auto op = rng() % 10;
        auto expected = models[i];
        auto result = versions[i];
        if (op == 0) { result = a.insert(result, atom); expected.insert(text); }
        else if (op == 1) { result = a.erase(result, atom); expected.erase(text); }
        else if (op < 6) {
            a.reset_stats();
            result = combine(a, versions[i], versions[j], static_cast<int>(op - 2));
            require_no_key_work(a.stats());
            expected = model_combine(models[i], models[j], static_cast<int>(op - 2));
        } else if (op == 6 && !text.empty()) {
            const auto pos = rng() % text.size();
            auto edited = text;
            edited[pos] = edited[pos] == '0' ? '1' : '0';
            const auto changed = a.flip_bit(atom, pos);
            require(a.equal(changed, admit(edited)), "random key edit differs from raw import");
            result = a.insert(result, changed); expected.insert(edited);
        } else if (op == 7 && !expected.empty()) {
            const std::string old_text = *std::next(expected.begin(), static_cast<long>(rng() % expected.size()));
            if (!old_text.empty()) {
                const auto pos = rng() % old_text.size();
                auto edited = old_text;
                edited[pos] = edited[pos] == '0' ? '1' : '0';
                const std::array<BitChange, 1> change{{{pos, edited[pos] == '1'}}};
                result = a.edit_member(result, registry.at(old_text), change);
                expected.erase(old_text); expected.insert(edited); (void)admit(edited);
            }
        } else if (op == 8 && !expected.empty()) {
            const std::string old_text = *std::next(expected.begin(), static_cast<long>(rng() % expected.size()));
            result = a.replace(result, registry.at(old_text), atom);
            expected.erase(old_text); expected.insert(text);
        } else {
            const auto before = counts(a);
            require(a.contains_words(result, text.size(), pack(text)) == expected.contains(text),
                    "random raw contains mismatch");
            require(counts(a) == before, "random raw probe allocated persistent storage");
        }
        check_set(a, result, expected);
        check_set(a, versions[i], models[i]);
        check_set(a, versions[j], models[j]);
        versions.push_back(result); models.push_back(std::move(expected));
        ++branching_operations;
    }
    // All retained versions are checked again after the complete branching history.
    for (std::size_t i = 0; i < versions.size(); ++i) {
        check_set(a, versions[i], models[i]);
        std::vector<std::string> shuffled(models[i].begin(), models[i].end());
        std::shuffle(shuffled.begin(), shuffled.end(), rng);
        auto rebuilt = a.empty_set();
        for (const auto& text : shuffled) rebuilt = a.insert(rebuilt, registry.at(text));
        require(a.equal(rebuilt, versions[i]), "random independently rebuilt set differs");
        a.reset_stats();
        require(a.equal(a.unite(versions[i], rebuilt), rebuilt), "independent equal union mismatch");
        require(a.stats().sets.combine_calls == 1 && a.stats().sets.new_nodes == 0,
                "independently built equal union missed constant shortcut");
        require_no_key_work(a.stats());
    }
}

int main() {
    try {
        keys_and_boundaries();
        edits_and_ownership();
        batch_path_counters();
        exhaustive_sets();
        branching(1, 2);
        branching(0xdeadbeefULL, 0x12345678ULL);
        std::cout << "{\n  \"status\": \"passed\",\n"
#ifdef BITATLAS_FORCE_HASH_COLLISIONS
                  << "  \"forced_hash_collisions\": true,\n"
#else
                  << "  \"forced_hash_collisions\": false,\n"
#endif
                  << "  \"assertions\": " << assertions << ",\n"
                  << "  \"all_binary_strings_through_length\": 8,\n"
                  << "  \"exhaustive_mixed_length_set_universe\": 7,\n"
                  << "  \"algebra_cases\": " << algebra_cases << ",\n"
                  << "  \"branching_operations\": " << branching_operations << ",\n"
                  << "  \"exact_batch_path_cases\": " << exact_path_checks << "\n}\n";
    } catch (const std::exception& e) {
        std::cerr << "FAILED: " << e.what() << '\n';
        return 1;
    }
}
