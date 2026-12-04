#include "prefixfold.hpp"
#include <iostream>
#include <set>
#include <sstream>

using prefixfold::Manager;
using Words = std::vector<std::uint64_t>;

static void row(const char* experiment, const char* operation, Manager& manager,
                std::uint64_t before, std::uint64_t after, std::size_t depth,
                std::size_t distinct, const Manager::Counters& c,
                std::uint64_t eager_keys = 0, std::uint64_t eager_words = 0) {
    std::cout << experiment << ',' << operation << ',' << manager.width() << ','
              << manager.word_count() << ',' << before << ',' << after << ','
              << depth << ',' << distinct << ',' << c.trie_visits << ','
              << c.bit_tests << ',' << c.key_word_comparisons << ','
              << c.trie_nodes_created << ',' << c.profile_visits << ','
              << c.profile_nodes_created << ',' << c.raw_words_ingested << ','
              << eager_keys << ',' << eager_words << '\n';
}

static void eager_round(const char* experiment, Manager& manager,
                        const std::vector<Words>& input, std::size_t depth,
                        std::size_t distinct, std::uint64_t expected) {
    std::set<Words> output;
    std::uint64_t keys = 0, words = 0;
    for (const auto& source : input) {
        auto key = source; // eager key materialization copies q words
        ++keys;
        for (std::size_t i = 0; i < key.size(); ++i) {
            ++words;
            const auto start = i * 64;
            if (start >= depth) key[i] = 0;
            else if (depth - start < 64)
                key[i] &= ~std::uint64_t{0} << (64 - (depth - start));
        }
        output.insert(std::move(key));
    }
    if (output.size() != expected) throw std::logic_error("eager oracle disagrees");
    row(experiment, "eager_round", manager, input.size(), output.size(), depth,
        distinct, {}, keys, words);
}

static void one_case(const char* experiment, std::size_t width, std::size_t n) {
    Manager manager(width);
    auto version = manager.empty();
    std::vector<Words> inputs;
    for (std::size_t i = 0; i < n; ++i) {
        std::ostringstream hex; hex << std::hex << i;
        auto key = manager.from_hex(hex.str());
        inputs.push_back(manager.to_words(key));
        version = manager.add(version, key);
    }
    const auto distinct = manager.populated_depths(version);
    const auto depth = width - 1;
    const auto insertion = manager.from_hex("1");
    auto equality_query = manager.from_words(inputs.back());

    manager.reset_counters();
    const auto projected = manager.round(version, depth);
    row(experiment, "round", manager, version.size(), projected.size(), depth,
        distinct, manager.counters());
    if (projected.size() != n / 2) throw std::logic_error("round count mismatch");

    manager.reset_counters();
    const auto modified = manager.add(projected, insertion);
    row(experiment, "add_after_round", manager, projected.size(), modified.size(), depth,
        manager.populated_depths(projected), manager.counters());
    if (modified.size() != projected.size() + 1) throw std::logic_error("point edit mismatch");

    manager.reset_counters();
    const bool found = manager.contains(version, equality_query);
    row(experiment, "contains_equal_raw", manager, version.size(), version.size(), width,
        distinct, manager.counters());
    if (!found) throw std::logic_error("raw equality query failed");

    manager.reset_counters();
    const auto lazy = manager.lazy_round(version, depth);
    row(experiment, "lazy_round_factory", manager, version.size(), n / 2, depth,
        distinct, manager.counters());
    if (lazy.size() != n / 2) throw std::logic_error("lazy count mismatch");

    eager_round(experiment, manager, inputs, depth, distinct, n / 2);
}

int main() {
    std::cout << "experiment,operation,width_bits,words_per_key,n_before,n_after,cutoff,"
                 "populated_depths,trie_visits,bit_tests,key_word_comparisons,"
                 "trie_nodes_created,profile_visits,profile_nodes_created,"
                 "raw_words_ingested,eager_keys_scanned,eager_words_processed\n";
    for (unsigned exponent = 6; exponent <= 16; exponent += 2)
        one_case("cardinality_scaling", 64, std::size_t{1} << exponent);
    for (const std::size_t width : {64U, 65U, 257U, 1024U, 4096U, 65536U})
        one_case("width_scaling", width, 1024);

    for (std::size_t width = 16; width <= 1024; width *= 2) {
        Manager manager(width);
        auto version = manager.add(manager.empty(), manager.from_words(Words(manager.word_count(), 0)));
        for (std::size_t d = 0; d < width; ++d) {
            Words words(manager.word_count(), 0);
            words[d / 64] |= std::uint64_t{1} << (63 - d % 64);
            version = manager.add(version, manager.from_words(std::move(words)));
        }
        const auto cutoff = width / 3;
        manager.reset_counters();
        const auto projected = manager.round(version, cutoff);
        row("profile_scaling", "round", manager, version.size(), projected.size(), cutoff,
            manager.populated_depths(version), manager.counters());
        if (projected.size() != cutoff + 1) throw std::logic_error("comb coarsening mismatch");
        manager.validate(projected);
    }
}
