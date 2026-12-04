// Reproducible operation-count experiments, not elapsed-time benchmarks.
// Build from project root (one line):
// g++ -std=c++20 -O2 -Wall -Wextra -Wpedantic -Iinclude benchmarks/benchmark.cpp -o build/benchmark
// Run: ./build/benchmark results
#include "bitatlas.hpp"

#include <array>
#include <cmath>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

using bitatlas::BitAtlas;
using bitatlas::BitChange;
using U = std::uint64_t;

namespace {
constexpr U seed_a = 0x434f554e54534554ULL;
constexpr U seed_b = 0x42495441544c4153ULL;

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

struct Row {
    std::string scenario, operation, phase;
    U n = 0, words = 0, changed_words = 0, delta = 0;
    U result_size = 0;
    // Analytic comparison only: one complete scan of a flat immutable key.
    // This is NOT a measured Durable7 operation or a claimed universal lower bound.
    U modeled_flat_scan_words = 0;
    double scale_reference = 0;
    bool root_equal = false;
    BitAtlas::Stats stats;
};

std::vector<Row> rows;

U payload_work(const BitAtlas::Stats& s) {
    return s.words.raw_words + s.words.block_probes + s.words.block_requests +
           s.words.edit_visits + s.words.word_reads;
}

void add(Row r) { rows.push_back(std::move(r)); }

BitAtlas::Bits scalar(BitAtlas& a, U value) {
    const std::array<U, 1> word{value};
    return a.intern_words(64, word);
}

BitAtlas::Set binary_op(BitAtlas& a, BitAtlas::Set x, BitAtlas::Set y, int op) {
    if (op == 0) return a.unite(x, y);
    if (op == 1) return a.intersect(x, y);
    if (op == 2) return a.difference(x, y);
    return a.symmetric_difference(x, y);
}

const std::array<std::string, 4> op_names{
    "union", "intersection", "difference", "symmetric_difference"};

void single_bit_replacement() {
    for (U m : {1ULL, 16ULL, 256ULL, 4096ULL, 65536ULL}) {
        BitAtlas a(seed_a, seed_b);
        std::vector<U> raw(static_cast<std::size_t>(m));
        for (U j = 0; j < m; ++j) raw[j] = bitatlas::mix_word(j + 1234567);
        raw[0] &= ~U{255};
        const auto base = a.intern_words(64 * m, raw);
        auto s = a.empty_set();
        std::vector<BitAtlas::Bits> keys;
        for (U i = 0; i < 256; ++i) {
            std::array<BitChange, 8> edits;
            for (U j = 0; j < 8; ++j) edits[j] = {j, bool((i >> j) & 1)};
            const auto key = a.edit_bits(base, edits);
            keys.push_back(key);
            s = a.insert(s, key);
        }
        require(a.size(s) == 256, "replacement fixture lost unique members");
        const auto old = keys[128];
        const U index = 64 * m - 1;
        const bool previous = a.bit(old, index); // fixture preparation
        const std::array<BitChange, 1> patch{{{index, !previous}}};
        a.reset_stats();
        const auto changed = a.edit_member(s, old, patch);
        const auto measured = a.stats();
        require(measured.words.raw_words == 0, "member edit inspected raw input");
        require(a.size(changed) == 256 && a.contains(s, old) &&
                    !a.contains(changed, old), "member replacement result incorrect");
        require(a.bit(old, index) == previous, "old bitvector was mutated");
        add({"single_bit_member_replacement", "edit_member", "measured_operation",
             256, m, 1, 2, a.size(changed), m,
             1 + std::log2(static_cast<double>(m)), false, measured});
    }
}

void sparse_word_batches() {
    constexpr U m = 65536;
    for (U t : {1ULL, 4ULL, 16ULL, 64ULL, 256ULL, 1024ULL, 4096ULL, 16384ULL, 65536ULL}) {
        // Fresh arena keeps each measured edit independent of earlier results.
        BitAtlas a(seed_a, seed_b);
        std::vector<U> raw(m, 0);
        const auto base = a.intern_words(64 * m, raw);
        std::vector<BitChange> edits;
        for (U j = 0; j < t; ++j) edits.push_back({64 * (j * (m / t)), true});
        a.reset_stats();
        const auto changed = a.edit_bits(base, edits);
        const auto measured = a.stats();
        require(measured.words.raw_words == 0, "batch edit inspected raw input");
        require(!a.equal(base, changed), "batch edit made no change");
        for (const auto e : edits) require(a.bit(changed, e.index), "batch edit missing bit");
        // Equally spaced positions have exactly t*(log2(m/t)+2)-1 visited nodes.
        const U predicted = t * (static_cast<U>(std::log2(double(m / t))) + 2) - 1;
        require(measured.words.edit_visits == predicted, "unexpected dyadic frontier count");
        add({"sparse_word_batch", "edit_bits", "measured_operation",
             0, m, t, 0, 0, m,
             t * (1 + std::log2(static_cast<double>(m) / t)), false, measured});
    }
}

void canonical_equal_sets() {
    for (U n : {1ULL, 16ULL, 256ULL, 4096ULL, 16384ULL}) {
        BitAtlas a(seed_a, seed_b);
        std::vector<BitAtlas::Bits> keys;
        auto s = a.empty_set(), rebuilt = a.empty_set();
        for (U j = 0; j < n; ++j) {
            auto key = scalar(a, j);
            keys.push_back(key);
            s = a.insert(s, key);
        }
        for (U j = n; j > 0; --j) rebuilt = a.insert(rebuilt, keys[j - 1]);
        a.reset_stats();
        const bool same = a.equal(s, rebuilt);
        const auto equality_stats = a.stats();
        require(same, "canonical equality failed after reverse insertion");
        add({"independently_rebuilt_equal_sets", "equal", "measured_operation",
             n, 1, 0, 0, n, 0, 1, same, equality_stats});
        for (int op = 0; op < 4; ++op) {
            a.reset_stats();
            const auto result = binary_op(a, s, rebuilt, op);
            const auto measured = a.stats();
            const U expected = op < 2 ? n : 0;
            require(a.size(result) == expected, "equal-set algebra result incorrect");
            require(measured.sets.combine_calls == 1 &&
                    measured.sets.structural_calls() == 1 &&
                    measured.sets.new_nodes == 0 && payload_work(measured) == 0,
                    "equal-set algebra did unexpected work");
            add({"independently_rebuilt_equal_sets", op_names[op], "measured_operation",
                 n, 1, 0, 0, expected, 0, 1, same, measured});
        }
    }
}

void nearby_sets() {
    for (U n : {1024ULL, 4096ULL, 16384ULL}) {
        for (U d : {2ULL, 16ULL, 128ULL}) {
            for (int op = 0; op < 4; ++op) {
                // A fresh arena for EACH operation prevents previous algebra
                // operations from warming the node interning table.
                BitAtlas a(seed_a, seed_b);
                std::vector<BitAtlas::Bits> keys;
                auto s = a.empty_set();
                for (U j = 0; j < n; ++j) {
                    auto key = scalar(a, j);
                    keys.push_back(key);
                    s = a.insert(s, key);
                }
                auto changed = s;
                const U replacements = d / 2;
                for (U j = 0; j < replacements; ++j) {
                    const auto fresh = scalar(a, n + j);
                    changed = a.replace(changed, keys[j * (n / replacements)], fresh);
                }
                require(a.size(s) == n && a.size(changed) == n,
                        "nearby fixture has wrong size");
                a.reset_stats();
                const auto result = binary_op(a, s, changed, op);
                const auto measured = a.stats();
                const U expected = op == 0 ? n + replacements :
                    op == 1 ? n - replacements : op == 2 ? replacements : d;
                require(a.size(result) == expected, "nearby-set algebra result incorrect");
                require(payload_work(measured) == 0 && measured.atom_requests == 0,
                        "handle algebra touched payload words");
                const double q = static_cast<double>(d);
                const double N = static_cast<double>(n + replacements);
                add({"nearby_sets", op_names[op], "measured_operation",
                     n, 1, 0, d, expected, 0,
                     1 + q * std::log2(1 + N / q), false, measured});
            }
        }
    }
}

void raw_rebuild_of_long_payloads() {
    constexpr U n = 64, m = 4096;
    BitAtlas a(seed_a, seed_b);
    auto first = a.empty_set(), second = a.empty_set();
    std::vector<U> raw(m);
    for (U j = 0; j < m; ++j) raw[j] = bitatlas::mix_word(j + 800);
    // Both passes read all their own supplied words. Shared IDs do not erase
    // the input-reading cost; only later handle operations avoid that cost.
    for (int pass = 0; pass < 2; ++pass) {
        a.reset_stats();
        for (U step = 0; step < n; ++step) {
            const U j = pass == 0 ? step : n - step - 1;
            raw[0] = j;
            const auto key = a.intern_words(64 * m, raw);
            if (pass == 0) first = a.insert(first, key);
            else second = a.insert(second, key);
        }
        const auto measured = a.stats();
        require(measured.words.raw_words == n * m, "raw rebuild input count wrong");
        if (pass == 1) require(measured.new_atoms == 0 && measured.words.new_blocks == 0,
                               "second raw build failed canonical payload reuse");
        add({"independent_long_payload_input", pass == 0 ? "first_build" : "second_build",
             "measured_preparation", n, m, 0, 0, n, 0, double(n * m),
             false, measured});
    }
    a.reset_stats();
    const bool same = a.equal(first, second);
    const auto measured = a.stats();
    require(same && payload_work(measured) == 0, "long payload equality failed");
    add({"independent_long_payload_input", "equal", "measured_operation",
         n, m, 0, 0, n, 0, 1, same, measured});
    a.reset_stats();
    const auto result = a.unite(first, second);
    const auto union_stats = a.stats();
    require(a.equal(first, result) && union_stats.sets.combine_calls == 1 &&
                payload_work(union_stats) == 0, "long-payload equal union did excess work");
    add({"independent_long_payload_input", "union", "measured_operation",
         n, m, 0, 0, n, 0, 1, same, union_stats});
}

void write_results(const std::filesystem::path& directory) {
    std::filesystem::create_directories(directory);
    std::ofstream csv(directory / "operation_counts.csv");
    std::ofstream json(directory / "operation_counts.json");
    if (!csv || !json) throw std::runtime_error("cannot open result output");
    csv << "scenario,operation,phase,n,word_count,changed_words,delta,result_size,"
           "modeled_flat_scan_words,scale_reference,root_equal,raw_words,block_probes,"
           "block_requests,new_blocks,edit_visits,word_reads,atom_requests,new_atoms,"
           "combine_calls,split_calls,join_calls,relation_calls,structural_calls,"
           "intern_attempts,new_set_nodes,reused_set_nodes,contains_visits\n";
    json << "{\n  \"benchmark_kind\": \"instrumented_operation_counts\",\n"
            "  \"wall_time_claims\": false,\n"
            "  \"seed_a\": \"0x434f554e54534554\",\n"
            "  \"seed_b\": \"0x42495441544c4153\",\n"
            "  \"word_bits\": 64,\n"
            "  \"notes\": [\n"
            "    \"modeled_flat_scan_words is an analytic full-payload scan count, not a measurement of Durable7 or another library.\",\n"
            "    \"Set structural_calls counts combine, split, join and relation recursion only; intern_attempts and contains_visits are separate counters.\",\n"
            "    \"Counters are sampled immediately after the measured operation; validation is excluded.\",\n"
            "    \"Near-equal set rows use a fresh identically seeded arena per operation.\",\n"
            "    \"Raw long-payload admission is reported separately and charged in full.\",\n"
            "    \"These fixed-seed observations illustrate bounds; they do not establish expectation over random priorities.\"\n"
            "  ],\n  \"rows\": [\n";
    for (std::size_t i = 0; i < rows.size(); ++i) {
        const auto& r = rows[i]; const auto& w = r.stats.words; const auto& s = r.stats.sets;
        csv << r.scenario << ',' << r.operation << ',' << r.phase << ','
            << r.n << ',' << r.words << ',' << r.changed_words << ',' << r.delta << ','
            << r.result_size << ',' << r.modeled_flat_scan_words << ','
            << std::setprecision(12) << r.scale_reference << ',' << r.root_equal << ','
            << w.raw_words << ',' << w.block_probes << ',' << w.block_requests << ','
            << w.new_blocks << ',' << w.edit_visits << ',' << w.word_reads << ','
            << r.stats.atom_requests << ',' << r.stats.new_atoms << ','
            << s.combine_calls << ',' << s.split_calls << ',' << s.join_calls << ','
            << s.relation_calls << ',' << s.structural_calls() << ','
            << s.intern_attempts << ',' << s.new_nodes << ',' << s.reused_nodes << ','
            << s.contains_visits << '\n';
        json << "    {\"scenario\":\"" << r.scenario << "\",\"operation\":\"" << r.operation
             << "\",\"phase\":\"" << r.phase << "\",\"n\":" << r.n
             << ",\"word_count\":" << r.words << ",\"changed_words\":" << r.changed_words
             << ",\"delta\":" << r.delta << ",\"result_size\":" << r.result_size
             << ",\"modeled_flat_scan_words\":" << r.modeled_flat_scan_words
             << ",\"scale_reference\":" << std::setprecision(12) << r.scale_reference
             << ",\"root_equal\":" << (r.root_equal ? "true" : "false")
             << ",\"raw_words\":" << w.raw_words << ",\"block_probes\":" << w.block_probes
             << ",\"block_requests\":" << w.block_requests << ",\"new_blocks\":" << w.new_blocks
             << ",\"edit_visits\":" << w.edit_visits << ",\"word_reads\":" << w.word_reads
             << ",\"atom_requests\":" << r.stats.atom_requests << ",\"new_atoms\":" << r.stats.new_atoms
             << ",\"combine_calls\":" << s.combine_calls << ",\"split_calls\":" << s.split_calls
             << ",\"join_calls\":" << s.join_calls << ",\"relation_calls\":" << s.relation_calls
             << ",\"structural_calls\":" << s.structural_calls()
             << ",\"intern_attempts\":" << s.intern_attempts << ",\"new_set_nodes\":" << s.new_nodes
             << ",\"reused_set_nodes\":" << s.reused_nodes
             << ",\"contains_visits\":" << s.contains_visits << '}'
             << (i + 1 == rows.size() ? "\n" : ",\n");
    }
    json << "  ]\n}\n";
    if (!csv || !json) throw std::runtime_error("failed while writing results");
}
} // namespace

int main(int argc, char** argv) {
    try {
        single_bit_replacement();
        sparse_word_batches();
        canonical_equal_sets();
        nearby_sets();
        raw_rebuild_of_long_payloads();
        const auto directory = argc > 1 ? std::filesystem::path(argv[1]) :
                                         std::filesystem::path("results");
        write_results(directory);
        std::cout << "{\"status\":\"passed\",\"rows\":" << rows.size()
                  << ",\"output\":\"" << directory.generic_string() << "\"}\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "benchmark failed: " << e.what() << '\n';
        return 1;
    }
}
