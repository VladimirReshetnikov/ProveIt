#pragma once

// BitAtlas exact canonical set layer. C++20; standard library only.
// Atom and set IDs belong to one SetArena. IDs are never recycled.
// A SetArena retains all registered atoms and constructed nodes until destruction.
// The integer ordering of AtomId is an internal order, not bitvector lexicographic order.

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <random>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace bitatlas {

using AtomId = std::uint64_t;
using SetId = std::uint64_t;

class SetArena {
 public:
  struct Stats {
    std::uint64_t combine_calls = 0;
    std::uint64_t split_calls = 0;
    std::uint64_t join_calls = 0;
    std::uint64_t intern_attempts = 0;
    std::uint64_t new_nodes = 0;
    std::uint64_t reused_nodes = 0;
    std::uint64_t contains_visits = 0;
    std::uint64_t relation_calls = 0;
    std::uint64_t structural_calls() const noexcept {
      return combine_calls + split_calls + join_calls + relation_calls;
    }
  };

  // mt19937_64 makes experiments reproducible. Mathematical expected bounds
  // separately assume ideal independent priorities, not a cryptographic PRNG.
  explicit SetArena(std::uint64_t seed_a = 0x243f6a8885a308d3ULL,
                    std::uint64_t seed_b = 0x13198a2e03707344ULL)
      : nodes_by_key_(0, NodeHash{mix(seed_b)}),
        used_priorities_(0, PriorityHash{mix(seed_a)}) {
    std::seed_seq seeds{static_cast<std::uint32_t>(seed_a),
                        static_cast<std::uint32_t>(seed_a >> 32),
                        static_cast<std::uint32_t>(seed_b),
                        static_cast<std::uint32_t>(seed_b >> 32)};
    random_.seed(seeds);
    priorities_.push_back(Priority{});  // AtomId 0 is invalid.
    nodes_.push_back(Node{});           // SetId 0 is the empty set.
  }

  SetArena(const SetArena&) = delete;
  SetArena& operator=(const SetArena&) = delete;
  SetArena(SetArena&&) = delete;
  SetArena& operator=(SetArena&&) = delete;

  AtomId add_atom() {
    if (priorities_.size() == std::numeric_limits<AtomId>::max())
      throw std::length_error("BitAtlas atom ID space exhausted");
    Priority p;
    do { p = Priority{random_(), random_()}; }
    while (used_priorities_.contains(p));
    const auto id = static_cast<AtomId>(priorities_.size());
    auto [it, inserted] = used_priorities_.insert(p);
    (void)inserted;
    try { priorities_.push_back(p); }
    catch (...) { used_priorities_.erase(it); throw; }
    return id;
  }

  static constexpr SetId empty_set() noexcept { return 0; }
  std::size_t atom_count() const noexcept { return priorities_.size() - 1; }
  std::size_t node_count() const noexcept { return nodes_.size() - 1; }
  const Stats& stats() const noexcept { return stats_; }
  void reset_stats() noexcept { stats_ = Stats{}; }

  std::uint64_t cardinality(SetId root) const {
    check_set(root);
    return nodes_[root].size;
  }

  bool contains(SetId root, AtomId atom) const {
    check_set(root);
    check_atom(atom);
    while (root != 0) {
      ++stats_.contains_visits;
      const Node& n = nodes_[root];
      if (atom == n.atom) return true;
      root = atom < n.atom ? n.left : n.right;
    }
    return false;
  }

  SetId insert(SetId root, AtomId atom) {
    check_set(root);
    check_atom(atom);
    return insert_impl(root, atom);
  }

  SetId erase(SetId root, AtomId atom) {
    check_set(root);
    check_atom(atom);
    return erase_impl(root, atom);
  }

  SetId unite(SetId a, SetId b) { return checked_combine(a, b, Op::Union); }
  SetId intersect(SetId a, SetId b) { return checked_combine(a, b, Op::Intersection); }
  SetId difference(SetId a, SetId b) { return checked_combine(a, b, Op::Difference); }
  SetId symmetric_difference(SetId a, SetId b) { return checked_combine(a, b, Op::Xor); }

  // Common spelling aliases, useful for adapters.
  SetId set_union(SetId a, SetId b) { return unite(a, b); }
  SetId intersection(SetId a, SetId b) { return intersect(a, b); }

  bool equal(SetId a, SetId b) const {
    check_set(a); check_set(b);
    return a == b;
  }

  // Relations use the same canonical Boolean merger. They can intern nodes in
  // this monotonically retained arena, while every input root stays immutable.
  bool subset(SetId a, SetId b) {
    check_set(a); check_set(b);
    ++stats_.relation_calls;
    if (a == 0 || a == b) return true;
    if (b == 0 || nodes_[a].size > nodes_[b].size) return false;
    return combine(a, b, Op::Difference) == 0;
  }

  bool disjoint(SetId a, SetId b) {
    check_set(a); check_set(b);
    ++stats_.relation_calls;
    if (a == 0 || b == 0) return true;
    if (a == b) return false;
    return combine(a, b, Op::Intersection) == 0;
  }

  // Increasing registration IDs, deliberately not lexicographic key order.
  std::vector<AtomId> elements(SetId root) const {
    check_set(root);
    std::vector<AtomId> result;
    result.reserve(static_cast<std::size_t>(nodes_[root].size));
    std::vector<SetId> stack;
    while (root || !stack.empty()) {
      while (root) { stack.push_back(root); root = nodes_[root].left; }
      root = stack.back(); stack.pop_back();
      result.push_back(nodes_[root].atom);
      root = nodes_[root].right;
    }
    return result;
  }

  // Exact structural invariant audit, intended for tests and diagnostics.
  bool validate(SetId root) const {
    check_set(root);
    struct Frame { SetId node; AtomId lower, upper; };
    std::vector<Frame> stack;
    if (root) stack.push_back({root, 0, std::numeric_limits<AtomId>::max()});
    std::uint64_t seen = 0;
    while (!stack.empty()) {
      const Frame f = stack.back(); stack.pop_back();
      if (f.node == 0 || f.node >= nodes_.size()) return false;
      const Node& n = nodes_[f.node];
      if (n.atom == 0 || n.atom >= priorities_.size() ||
          n.atom <= f.lower || n.atom >= f.upper ||
          n.left >= nodes_.size() || n.right >= nodes_.size()) return false;
      if (n.size != 1 + nodes_[n.left].size + nodes_[n.right].size) return false;
      const auto it = nodes_by_key_.find(NodeKey{n.atom, n.left, n.right});
      if (it == nodes_by_key_.end() || it->second != f.node) return false;
      if (n.left) {
        if (!higher(n.atom, nodes_[n.left].atom)) return false;
        stack.push_back({n.left, f.lower, n.atom});
      }
      if (n.right) {
        if (!higher(n.atom, nodes_[n.right].atom)) return false;
        stack.push_back({n.right, n.atom, f.upper});
      }
      ++seen;
    }
    return seen == nodes_[root].size;
  }

 private:
  struct Priority {
    std::uint64_t hi = 0, lo = 0;
    bool operator==(const Priority&) const = default;
  };
  struct Node {
    AtomId atom = 0;
    SetId left = 0, right = 0;
    std::uint64_t size = 0;
  };
  struct NodeKey {
    AtomId atom;
    SetId left, right;
    bool operator==(const NodeKey&) const = default;
  };
  static std::uint64_t mix(std::uint64_t x) noexcept {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
  }
  struct PriorityHash {
    std::uint64_t salt;
    std::size_t operator()(const Priority& p) const noexcept {
#ifdef BITATLAS_FORCE_HASH_COLLISIONS
      (void)p;
      return 0;
#else
      return static_cast<std::size_t>(mix(p.hi ^ salt) ^ mix(p.lo + salt));
#endif
    }
  };
  struct NodeHash {
    std::uint64_t salt;
    std::size_t operator()(const NodeKey& k) const noexcept {
#ifdef BITATLAS_FORCE_HASH_COLLISIONS
      (void)k;
      return 0;
#else
      return static_cast<std::size_t>(mix(k.atom ^ salt) ^
             mix(k.left + 0x9e3779b97f4a7c15ULL) ^
             mix(k.right + 0xd1b54a32d192ed03ULL));
#endif
    }
  };
  enum class Op { Union, Intersection, Difference, Xor };
  struct Split { SetId lower; bool found; SetId upper; };

  std::vector<Priority> priorities_;
  std::vector<Node> nodes_;
  std::unordered_map<NodeKey, SetId, NodeHash> nodes_by_key_;
  std::unordered_set<Priority, PriorityHash> used_priorities_;
  std::mt19937_64 random_;
  mutable Stats stats_;

  void check_atom(AtomId id) const {
    if (id == 0 || id >= priorities_.size())
      throw std::out_of_range("BitAtlas invalid atom ID for this arena");
  }
  void check_set(SetId id) const {
    if (id >= nodes_.size())
      throw std::out_of_range("BitAtlas invalid set ID for this arena");
  }
  bool higher(AtomId a, AtomId b) const noexcept {
    const Priority x = priorities_[a], y = priorities_[b];
    return x.hi > y.hi || (x.hi == y.hi && x.lo > y.lo);
  }

  SetId make_node(AtomId atom, SetId left, SetId right) {
    ++stats_.intern_attempts;
    const NodeKey key{atom, left, right};
    if (const auto it = nodes_by_key_.find(key); it != nodes_by_key_.end()) {
      ++stats_.reused_nodes;
      return it->second;
    }
    if (nodes_.size() == std::numeric_limits<SetId>::max())
      throw std::length_error("BitAtlas node ID space exhausted");
    const auto id = static_cast<SetId>(nodes_.size());
    const auto count = 1 + nodes_[left].size + nodes_[right].size;
    auto [it, inserted] = nodes_by_key_.emplace(key, id);
    (void)inserted;
    try { nodes_.push_back(Node{atom, left, right, count}); }
    catch (...) { nodes_by_key_.erase(it); throw; }
    ++stats_.new_nodes;
    return id;
  }

  Split split(SetId root, AtomId atom) {
    ++stats_.split_calls;
    if (root == 0) return {0, false, 0};
    const Node n = nodes_[root];  // Recursive allocation may reallocate nodes_.
    if (atom == n.atom) return {n.left, true, n.right};
    if (atom < n.atom) {
      const Split s = split(n.left, atom);
      return {s.lower, s.found, make_node(n.atom, s.upper, n.right)};
    }
    const Split s = split(n.right, atom);
    return {make_node(n.atom, n.left, s.lower), s.found, s.upper};
  }

  // Precondition: every atom in left is less than every atom in right.
  SetId join(SetId left, SetId right) {
    ++stats_.join_calls;
    if (!left) return right;
    if (!right) return left;
    const Node a = nodes_[left], b = nodes_[right];
    if (higher(a.atom, b.atom))
      return make_node(a.atom, a.left, join(a.right, right));
    return make_node(b.atom, join(left, b.left), b.right);
  }

  SetId insert_impl(SetId root, AtomId atom) {
    if (!root) return make_node(atom, 0, 0);
    const Node n = nodes_[root];
    if (atom == n.atom) return root;
    if (higher(atom, n.atom)) {
      const Split s = split(root, atom);
      return make_node(atom, s.lower, s.upper);
    }
    if (atom < n.atom) {
      const SetId changed = insert_impl(n.left, atom);
      return changed == n.left ? root : make_node(n.atom, changed, n.right);
    }
    const SetId changed = insert_impl(n.right, atom);
    return changed == n.right ? root : make_node(n.atom, n.left, changed);
  }

  SetId erase_impl(SetId root, AtomId atom) {
    if (!root) return 0;
    const Node n = nodes_[root];
    if (atom == n.atom) return join(n.left, n.right);
    if (atom < n.atom) {
      const SetId changed = erase_impl(n.left, atom);
      return changed == n.left ? root : make_node(n.atom, changed, n.right);
    }
    const SetId changed = erase_impl(n.right, atom);
    return changed == n.right ? root : make_node(n.atom, n.left, changed);
  }

  static bool keep(Op op, bool in_a, bool in_b) noexcept {
    switch (op) {
      case Op::Union: return in_a || in_b;
      case Op::Intersection: return in_a && in_b;
      case Op::Difference: return in_a && !in_b;
      case Op::Xor: return in_a != in_b;
    }
    return false;
  }

  SetId checked_combine(SetId a, SetId b, Op op) {
    check_set(a); check_set(b);
    return combine(a, b, op);
  }

  SetId combine(SetId a, SetId b, Op op) {
    ++stats_.combine_calls;
    if (a == b) return keep(op, true, true) ? a : 0;
    if (!a) return keep(op, false, true) ? b : 0;
    if (!b) return keep(op, true, false) ? a : 0;
    const Node x = nodes_[a], y = nodes_[b];
    AtomId pivot;
    SetId lower, upper;
    bool present;
    if (x.atom == y.atom) {
      pivot = x.atom;
      lower = combine(x.left, y.left, op);
      upper = combine(x.right, y.right, op);
      present = keep(op, true, true);
    } else if (higher(x.atom, y.atom)) {
      pivot = x.atom;
      const Split s = split(b, pivot);
      lower = combine(x.left, s.lower, op);
      upper = combine(x.right, s.upper, op);
      present = keep(op, true, s.found);
    } else {
      pivot = y.atom;
      const Split s = split(a, pivot);
      lower = combine(s.lower, y.left, op);
      upper = combine(s.upper, y.right, op);
      present = keep(op, s.found, true);
    }
    return present ? make_node(pivot, lower, upper) : join(lower, upper);
  }
};

}  // namespace bitatlas
