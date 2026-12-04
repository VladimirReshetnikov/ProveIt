#include "prefixfold.hpp"

#include <array>
#include <iostream>
#include <random>
#include <set>
#include <sstream>

using prefixfold::Manager;

namespace {
std::uint64_t checks = 0;
void require(bool condition, const char* message) {
    ++checks;
    if (!condition) throw std::runtime_error(message);
}

template<class F> void rejects(F f) {
    bool rejected = false;
    try { f(); } catch (const std::invalid_argument&) { rejected = true; }
      catch (const std::out_of_range&) { rejected = true; }
    require(rejected, "invalid input was accepted");
}

using Words = std::vector<std::uint64_t>;
using Model = std::set<Words>;

Words rounded(Words key, std::size_t cap) {
    for (std::size_t i = 0; i < key.size(); ++i) {
        const auto start = 64 * i;
        if (start >= cap) key[i] = 0;
        else if (cap - start < 64) key[i] &= ~std::uint64_t{0} << (64 - (cap - start));
    }
    return key;
}

Model rounded(const Model& model, std::size_t cap) {
    Model result;
    for (const auto& key : model) result.insert(rounded(key, cap));
    return result;
}

void check(Manager& manager, const Manager::Version& version, const Model& model,
           bool all_depths = true) {
    manager.validate(version);
    require(version.size() == model.size(), "wrong cached cardinality");
    Model actual;
    Words previous;
    for (const auto& key : manager.enumerate(version)) {
        const auto words = manager.to_words(key);
        if (!previous.empty()) require(previous < words, "wrong enumeration order");
        previous = words;
        actual.insert(words);
        require(manager.contains(version, key), "enumerated key absent");
    }
    require(actual == model, "set differs from reference model");
    if (all_depths) {
        std::vector<std::uint64_t> counts;
        for (std::size_t d = 0; d <= manager.width(); ++d) {
            counts.push_back(rounded(model, d).size());
            require(manager.distinct_prefixes(version, d) == counts.back(), "wrong prefix count");
        }
        for (std::uint64_t k = 1; k <= version.size(); ++k) {
            std::size_t expected = 0;
            while (counts[expected] < k) ++expected;
            require(manager.prefix_for_count(version, k) == expected, "wrong inverse prefix count");
            std::size_t finest = manager.width();
            while (counts[finest] > k) --finest;
            require(manager.depth_for_budget(version, k) == finest, "wrong budget depth");
            require(manager.coarsen_to_budget(version, k).size() == counts[finest],
                    "wrong budget coarsening count");
        }
    }
}

void exhaustive_small() {
    Manager manager(3);
    std::array<Manager::Key, 8> keys;
    for (unsigned x = 0; x < 8; ++x) keys[x] = manager.from_uint64(x);
    for (unsigned mask = 0; mask < 256; ++mask) {
        auto base = manager.empty();
        Model model;
        for (unsigned x = 0; x < 8; ++x) if ((mask >> x) & 1U) {
            base = manager.add(base, keys[x]); model.insert(manager.to_words(keys[x]));
        }
        check(manager, base, model);
        for (unsigned d = 0; d <= 3; ++d) {
            const auto v = manager.round(base, d);
            const auto target = rounded(model, d);
            check(manager, v, target);
            manager.reset_counters();
            const auto lazy = manager.lazy_round(base, d);
            const auto factory_cost = manager.counters();
            require(factory_cost.trie_visits == 0 && factory_cost.profile_visits == 0
                    && factory_cost.trie_nodes_created == 0 && factory_cost.profile_nodes_created == 0,
                    "lazy projection is not a constant-work handle operation");
            require(lazy.size() == target.size(), "wrong lazy projected count");
            check(manager, manager.materialize(lazy), target);
            for (unsigned x = 0; x < 8; ++x) {
                require(manager.contains(lazy, keys[x]) == target.contains(manager.to_words(keys[x])),
                        "lazy membership mismatch");
                auto add_model = target; add_model.insert(manager.to_words(keys[x]));
                auto del_model = target; del_model.erase(manager.to_words(keys[x]));
                const auto added = manager.add(v, keys[x]);
                const auto removed = manager.remove(v, keys[x]);
                check(manager, added, add_model);
                check(manager, removed, del_model);
                require(manager.contains(v, keys[x]) == target.contains(manager.to_words(keys[x])),
                        "membership after coarsening");
                if (target.contains(manager.to_words(keys[x])))
                    require(added.same_handle(v), "present insertion lost identity");
                else require(removed.same_handle(v), "absent deletion lost identity");
                for (unsigned e = 0; e <= 3; ++e)
                    check(manager, manager.round(added, e), rounded(add_model, e));
            }
            check(manager, base, model); // unchanged ancestors, including hidden leaves
        }
    }
    std::cout << "exhaustive_width3: passed (all 256 sets, every cutoff and point edit)\n";
}

void exhaustive_algebra() {
    Manager manager(2);
    std::vector<Manager::Version> versions;
    std::vector<Model> models;
    for (unsigned mask = 0; mask < 16; ++mask) {
        auto v = manager.empty(); Model m;
        for (unsigned x = 0; x < 4; ++x) if ((mask >> x) & 1U) {
            auto key = manager.from_uint64(x); v = manager.add(v, key); m.insert(manager.to_words(key));
        }
        versions.push_back(v); models.push_back(m);
    }
    for (unsigned a = 0; a < 16; ++a) for (unsigned b = 0; b < 16; ++b) {
        Model un = models[a], in, di = models[a], sy = models[a];
        for (const auto& k : models[b]) {
            un.insert(k); di.erase(k);
            if (models[a].contains(k)) in.insert(k);
            if (sy.contains(k)) sy.erase(k); else sy.insert(k);
        }
        check(manager, manager.set_union(versions[a], versions[b]), un);
        check(manager, manager.intersection(versions[a], versions[b]), in);
        check(manager, manager.difference(versions[a], versions[b]), di);
        check(manager, manager.symmetric_difference(versions[a], versions[b]), sy);
    }
    std::cout << "exhaustive_algebra_width2: passed (all 256 version pairs, four operations)\n";
}

void random_branches() {
    std::mt19937_64 random(0x507265666978466fULL);
    const std::array<std::size_t, 11> widths{1, 2, 7, 31, 63, 64, 65, 127, 128, 257, 1025};
    for (const auto width : widths) {
        Manager manager(width);
        std::vector<Manager::Version> versions{manager.empty()};
        std::vector<Model> models(1);
        for (unsigned step = 0; step < 1500; ++step) {
            // Alternate deep edits and forks from arbitrarily old versions.
            const auto old = step % 3 ? versions.size() - 1 : random() % versions.size();
            auto v = versions[old]; auto model = models[old];
            Words words(manager.word_count());
            for (auto& word : words) word = random();
            if (width % 64) words.back() &= ~std::uint64_t{0} << (64 - width % 64);
            if (!model.empty() && step % 5 == 0) {
                auto it = model.begin(); std::advance(it, random() % model.size()); words = *it;
            }
            const auto key = manager.from_words(words);
            const auto choice = random() % 7;
            if (choice < 3) { v = manager.add(v, key); model.insert(words); }
            else if (choice < 5) { v = manager.remove(v, key); model.erase(words); }
            else {
                const auto depth = random() % (width + 1);
                v = manager.round(v, depth); model = rounded(model, depth);
            }
            versions.push_back(v); models.push_back(model);
            check(manager, v, model, step % 100 == 0);
            require(manager.contains(v, key) == model.contains(words), "random contains mismatch");
            const auto ancestor = random() % versions.size();
            check(manager, versions[ancestor], models[ancestor], false);
            if (step % 50 == 0) {
                // Round a key handle, then insert it into an unrelated old version.
                const auto cap = random() % (width + 1);
                const auto cutkey = manager.round_key(key, cap);
                auto branch_model = models[old]; branch_model.insert(rounded(words, cap));
                check(manager, manager.add(versions[old], cutkey), branch_model, false);
            }
        }
        for (std::size_t i = 0; i < versions.size(); i += 17)
            check(manager, versions[i], models[i], false);
        std::cout << "random_branching_width" << width << ": passed (1500 edits)\n";
    }
}

void profile_stress() {
    // A comb creates one branch at each depth. Cutoffs exercise large AVL height drops.
    Manager manager(257);
    auto v = manager.add(manager.empty(), manager.from_words(Words(5, 0)));
    Model model{Words(5, 0)};
    for (std::size_t p = 0; p < manager.width(); ++p) {
        Words words(5, 0); words[p / 64] = std::uint64_t{1} << (63 - p % 64);
        const auto key = manager.from_words(words); v = manager.add(v, key); model.insert(words);
    }
    check(manager, v, model);
    require(manager.populated_depths(v) == 257, "comb profile missing a depth");
    for (std::size_t d = 0; d <= 257; ++d) {
        auto cut = manager.round(v, d); auto expected = rounded(model, d);
        check(manager, cut, expected, false);
        auto zero = manager.from_words(Words(5, 0));
        expected.erase(Words(5, 0));
        check(manager, manager.remove(cut, zero), expected, false);
        require(manager.distinct_prefixes(v, d) == d + 1, "comb rank wrong");
    }
    std::cout << "profile_comb_width257: passed (all cutoffs and collapsed-key deletions)\n";
}

void boundaries_and_work() {
    rejects([] { Manager invalid(0); });
    Manager a(65), b(65), tiny(3);
    rejects([&] { a.from_words({0}); });
    rejects([&] { a.from_words({0, 1}); });
    rejects([&] { tiny.from_uint64(8); });
    rejects([&] { tiny.from_hex("8"); });
    rejects([&] { a.from_hex("xyz"); });
    rejects([&] { a.from_hex("0x"); });
    rejects([&] { a.add(b.empty(), a.from_hex("1")); });
    rejects([&] { a.add(a.empty(), tiny.from_uint64(0)); });
    rejects([&] { a.round(a.empty(), 66); });
    rejects([&] { a.prefix_for_count(a.empty(), 1); });
    require(a.depth_for_budget(a.empty(), 0) == 65, "empty zero budget");
    rejects([&] { a.coarsen_to_budget(a.add(a.empty(), a.from_hex("1")), 0); });
    require(a.to_hex(a.from_hex("0x1ffffffffffffffff")) == "1ffffffffffffffff", "65-bit hex roundtrip");
    require(a.to_hex(a.from_hex("1")) == "00000000000000001", "hex leading zero padding");

    Manager manager(4097);
    auto words = Words(manager.word_count(), ~std::uint64_t{0});
    words.back() = std::uint64_t{1} << 63;
    auto key = manager.from_words(words);
    auto v = manager.add(manager.empty(), key);
    for (unsigned i = 0; i < 1000; ++i) {
        auto x = words; x[0] = i; v = manager.add(v, manager.from_words(std::move(x)));
    }
    manager.reset_counters();
    auto rounded_version = manager.round(v, 8);
    const auto cost = manager.counters();
    require(cost.trie_visits == 0 && cost.key_word_comparisons == 0
            && cost.trie_nodes_created == 0 && cost.raw_words_ingested == 0,
            "round scanned or copied bitvector trie contents");
    require(rounded_version.size() == 2, "large round dedup wrong");
    manager.reset_counters();
    auto same = manager.add(v, key);
    require(same.same_handle(v), "same key insert no-op identity");
    require(manager.counters().trie_nodes_created == 0
            && manager.counters().profile_nodes_created == 0, "no-op insertion allocated nodes");
    std::cout << "boundaries_and_complexity_probes: passed\n";
}
} // namespace

int main() {
    try {
        exhaustive_small();
        exhaustive_algebra();
        random_branches();
        profile_stress();
        boundaries_and_work();
        std::cout << "PASS: " << checks << " model/invariant checks\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "FAIL after " << checks << " checks: " << e.what() << '\n';
        return 1;
    }
}
