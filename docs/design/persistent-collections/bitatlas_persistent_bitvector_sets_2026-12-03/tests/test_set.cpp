#include "bitatlas_set.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using bitatlas::AtomId;
using bitatlas::SetArena;
using bitatlas::SetId;
using Model = std::set<AtomId>;

static std::uint64_t checks = 0;
static std::uint64_t algebra_cases = 0;
static std::uint64_t random_operations = 0;

static void require(bool condition, const std::string& message) {
  ++checks;
  if (!condition) throw std::runtime_error(message);
}

static Model model_combine(const Model& a, const Model& b, int op) {
  Model result;
  const auto out = std::inserter(result, result.end());
  switch (op) {
    case 0: std::set_union(a.begin(), a.end(), b.begin(), b.end(), out); break;
    case 1: std::set_intersection(a.begin(), a.end(), b.begin(), b.end(), out); break;
    case 2: std::set_difference(a.begin(), a.end(), b.begin(), b.end(), out); break;
    case 3: std::set_symmetric_difference(a.begin(), a.end(), b.begin(), b.end(), out); break;
    default: throw std::runtime_error("unknown model operation");
  }
  return result;
}

static SetId combine(SetArena& arena, SetId a, SetId b, int op) {
  ++algebra_cases;
  switch (op) {
    case 0: return arena.unite(a, b);
    case 1: return arena.intersect(a, b);
    case 2: return arena.difference(a, b);
    case 3: return arena.symmetric_difference(a, b);
    default: throw std::runtime_error("unknown set operation");
  }
}

static void check_model(const SetArena& arena, SetId root, const Model& model) {
  require(arena.cardinality(root) == model.size(), "cardinality mismatch");
  require(arena.elements(root) == std::vector<AtomId>(model.begin(), model.end()),
          "elements mismatch");
  require(arena.validate(root), "treap invariant failure");
}

static void exhaustive(std::uint64_t seed_a, std::uint64_t seed_b) {
  SetArena arena(seed_a, seed_b);
  constexpr unsigned width = 7;
  constexpr unsigned count = 1u << width;
  std::array<AtomId, width> atoms;
  for (auto& atom : atoms) atom = arena.add_atom();
  std::array<SetId, count> roots{};
  std::array<Model, count> models{};
  for (unsigned mask = 0; mask < count; ++mask) {
    for (unsigned bit = 0; bit < width; ++bit) {
      if (mask & (1u << bit)) {
        roots[mask] = arena.insert(roots[mask], atoms[bit]);
        models[mask].insert(atoms[bit]);
      }
    }
    SetId reverse = arena.empty_set();
    for (unsigned bit = width; bit-- > 0;)
      if (mask & (1u << bit)) reverse = arena.insert(reverse, atoms[bit]);
    require(reverse == roots[mask], "history-independent canonical identity failed");
    check_model(arena, roots[mask], models[mask]);
    for (unsigned bit = 0; bit < width; ++bit) {
      require(arena.contains(roots[mask], atoms[bit]) == bool(mask & (1u << bit)),
              "contains mismatch");
    }
  }
  for (unsigned a = 0; a < count; ++a) {
    for (unsigned b = 0; b < count; ++b) {
      const std::array<unsigned, 4> expected{a | b, a & b, a & ~b, a ^ b};
      for (int op = 0; op < 4; ++op) {
        const SetId result = combine(arena, roots[a], roots[b], op);
        require(result == roots[expected[op]], "exhaustive canonical algebra mismatch");
        check_model(arena, result, model_combine(models[a], models[b], op));
      }
      require(arena.equal(roots[a], roots[b]) == (a == b), "equality mismatch");
      require(arena.subset(roots[a], roots[b]) == ((a & ~b) == 0), "subset mismatch");
      require(arena.disjoint(roots[a], roots[b]) == ((a & b) == 0), "disjoint mismatch");
    }
    for (unsigned bit = 0; bit < width; ++bit) {
      require(arena.insert(roots[a], atoms[bit]) == roots[a | (1u << bit)],
              "exhaustive insert mismatch");
      require(arena.erase(roots[a], atoms[bit]) == roots[a & ~(1u << bit)],
              "exhaustive erase mismatch");
    }
    for (int op = 0; op < 4; ++op) {
      arena.reset_stats();
      const auto before = arena.node_count();
      const SetId result = combine(arena, roots[a], roots[a], op);
      require(result == (op < 2 ? roots[a] : 0), "identity shortcut result");
      require(arena.node_count() == before && arena.stats().new_nodes == 0,
              "equal-root merge allocated nodes");
      require(arena.stats().combine_calls == 1 && arena.stats().split_calls == 0 &&
                  arena.stats().join_calls == 0 && arena.stats().intern_attempts == 0,
              "equal-root merge did not stop at root");
    }
  }
  const auto late_atom = arena.add_atom();
  for (unsigned a = 0; a < count; ++a) {
    arena.reset_stats();
    require(arena.erase(roots[a], late_atom) == roots[a], "absent erase changed identity");
    require(arena.stats().new_nodes == 0, "absent erase allocated nodes");
    check_model(arena, roots[a], models[a]);
  }
  const SetId invalid = std::numeric_limits<SetId>::max();
  bool threw = false;
  try { (void)arena.contains(0, 0); } catch (const std::out_of_range&) { threw = true; }
  require(threw, "invalid atom zero accepted");
  threw = false;
  try { (void)arena.insert(invalid, atoms[0]); } catch (const std::out_of_range&) { threw = true; }
  require(threw, "invalid root accepted");
  threw = false;
  try { (void)arena.intersect(0, invalid); } catch (const std::out_of_range&) { threw = true; }
  require(threw, "invalid root bypassed by empty shortcut");
  threw = false;
  try { (void)arena.erase(0, invalid); } catch (const std::out_of_range&) { threw = true; }
  require(threw, "invalid atom bypassed by empty shortcut");
}

static void branching(std::uint64_t seed_a, std::uint64_t seed_b) {
  SetArena arena(seed_a, seed_b);
  std::mt19937_64 rng(seed_a ^ (seed_b << 1));
  constexpr std::size_t width = 96;
  std::vector<AtomId> atoms;
  for (std::size_t i = 0; i < width; ++i) atoms.push_back(arena.add_atom());
  std::vector<SetId> roots{0};
  std::vector<Model> models{Model{}};
  for (unsigned step = 0; step < 6000; ++step) {
    const auto a = static_cast<std::size_t>(rng() % roots.size());
    const auto b = static_cast<std::size_t>(rng() % roots.size());
    const auto atom = atoms[static_cast<std::size_t>(rng() % width)];
    const auto op = rng() % 10;
    SetId result;
    Model expected = models[a];
    if (op < 4) { result = arena.insert(roots[a], atom); expected.insert(atom); }
    else if (op < 6) { result = arena.erase(roots[a], atom); expected.erase(atom); }
    else {
      result = combine(arena, roots[a], roots[b], static_cast<int>(op - 6));
      expected = model_combine(models[a], models[b], static_cast<int>(op - 6));
    }
    check_model(arena, result, expected);
    check_model(arena, roots[a], models[a]);
    check_model(arena, roots[b], models[b]);
    require(arena.contains(result, atom) == expected.contains(atom), "random contains mismatch");
    require(arena.subset(roots[a], roots[b]) ==
                std::includes(models[b].begin(), models[b].end(), models[a].begin(), models[a].end()),
            "random subset mismatch");
    require(arena.disjoint(roots[a], roots[b]) == model_combine(models[a], models[b], 1).empty(),
            "random disjoint mismatch");
    roots.push_back(result);
    models.push_back(std::move(expected));
    ++random_operations;
  }
  // Reconstruct every retained version in a different insertion order.
  for (std::size_t i = 0; i < roots.size(); ++i) {
    check_model(arena, roots[i], models[i]);
    auto order = std::vector<AtomId>(models[i].begin(), models[i].end());
    std::shuffle(order.begin(), order.end(), rng);
    SetId rebuilt = 0;
    for (const AtomId atom : order) rebuilt = arena.insert(rebuilt, atom);
    require(rebuilt == roots[i], "independent reconstruction canonical mismatch");
  }
  // Empty and equal-operand behavior after many merges and retained versions.
  for (std::size_t i = 0; i < 100; ++i) {
    const SetId r = roots[static_cast<std::size_t>(rng() % roots.size())];
    require(arena.unite(r, 0) == r && arena.unite(0, r) == r, "empty union mismatch");
    require(arena.intersect(r, 0) == 0 && arena.intersect(0, r) == 0, "empty intersection mismatch");
    require(arena.difference(r, 0) == r && arena.difference(0, r) == 0, "empty difference mismatch");
    require(arena.symmetric_difference(r, 0) == r && arena.symmetric_difference(0, r) == r,
            "empty symmetric difference mismatch");
    arena.reset_stats();
    require(arena.equal(r, r) && arena.subset(r, r), "equal relation mismatch");
    require(arena.stats().contains_visits == 0 && arena.stats().new_nodes == 0,
            "equal relation descended or allocated");
  }
}

int main() {
  try {
    exhaustive(1, 2);
    exhaustive(0xdeadbeefULL, 0x12345678ULL);
    branching(1, 2);
    branching(0xdeadbeefULL, 0x12345678ULL);
    std::cout << "{\n  \"status\": \"passed\",\n  \"seed_pairs\": [[1, 2], [3735928559, 305419896]],\n"
              << "  \"assertions\": " << checks << ",\n"
              << "  \"exhaustive_universe_size\": 7,\n"
              << "  \"algebra_cases\": " << algebra_cases << ",\n"
              << "  \"random_branching_operations\": " << random_operations << ",\n"
              << "  \"random_universe_size\": 96\n}\n";
  } catch (const std::exception& e) {
    std::cerr << "FAILED: " << e.what() << '\n';
    return 1;
  }
}
