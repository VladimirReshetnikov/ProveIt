// Hourglass aggregator: a monotone priority queue with a monoid total.
//
//   insert(value, expiry)   expiry > now
//   advance(t)              t >= now; every item with expiry <= t expires
//   query()                 pointer to the monoid sum of the live values,
//                           or nullptr when nothing is alive (valid until the
//                           next non-const call)
//
// Op must be a commutative, associative  T operator()(const T&, const T&).
// The identity element is never materialized.  Single header, C++17, GCC/Clang.
//
// This is a port of src/hourglass.py; see the paper for the analysis.  The
// only difference is mechanical: tournament nodes hold pointers and alias a
// child when the other child is empty, so that no value is copied without
// being combined.

#pragma once

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <stdexcept>
#include <utility>
#include <vector>

namespace hourglass {

template <class T, class Op>
class Hourglass {
 public:
  explicit Hourglass(Op op = Op(), std::uint64_t start = 0) : op_(std::move(op)), now_(start) {
    dirty_.fill(false);
    node_.fill(nullptr);
  }

  Hourglass(const Hourglass&) = delete;             // internal pointers alias member storage
  Hourglass& operator=(const Hourglass&) = delete;

  std::uint64_t now() const { return now_; }
  std::size_t size() const { return size_; }
  int occupied_levels() const { return __builtin_popcountll(occ_); }

  void insert(const T& value, std::uint64_t expiry) {
    if (expiry <= now_) throw std::invalid_argument("expiry must be later than the current instant");
    const int j = 63 - __builtin_clzll(now_ ^ expiry);       // highest differing bit
    const std::uint64_t m = (expiry >> j) << j;              // roundest instant of (now, expiry]
    Level& lv = level_[j];
    if (lv.phase == kEmpty) {
      lv.phase = kFill;
      lv.center = m;
      lv.due = m;
      if (occ_ == 0 || m < min_due_) min_due_ = m;
      occ_ |= std::uint64_t{1} << j;
    }
    if (total_valid_) {                                      // growth is additive
      if (total_) {
        own_total_ = op_(*total_, value);                    // before acc changes: total_ may alias it
        total_ = &*own_total_;
      } else {
        own_total_ = value;
        total_ = &*own_total_;
      }
    }
    lv.expiry.push_back(expiry);
    lv.value.push_back(value);
    if (lv.acc) lv.acc = op_(*lv.acc, value); else lv.acc = value;
    touch(j);
    ++size_;
  }

  void advance(std::uint64_t t) {
    if (t < now_) throw std::invalid_argument("the clock cannot run backwards");
    now_ = t;
    if (occ_ == 0 || t < min_due_) return;
    for (std::uint64_t m = occ_; m != 0; m &= m - 1) {
      const int j = __builtin_ctzll(m);
      if (level_[j].due <= t) {
        if (level_[j].phase == kFill) flip(j, t); else drain(j, t);
      }
    }
    bool first = true;
    for (std::uint64_t m = occ_; m != 0; m &= m - 1) {
      const std::uint64_t d = level_[__builtin_ctzll(m)].due;
      if (first || d < min_due_) { min_due_ = d; first = false; }
    }
  }

  const T* query() {
    if (!total_valid_) {
      total_ = dirty_[1] ? clean(1) : node_[1];
      total_valid_ = true;
    }
    return total_;
  }

 private:
  enum : std::uint8_t { kEmpty = 0, kFill = 1, kDrain = 2 };
  static constexpr int kLeaves = 64;

  struct Level {
    std::uint8_t phase = kEmpty;
    std::uint64_t center = 0;
    std::uint64_t due = 0;                 // next instant at which this level changes
    std::vector<std::uint64_t> expiry;     // fill: insertion order; drain: live, latest first
    std::vector<T> value;                  // fill: the values
    std::optional<T> acc;                  // sum of everything on the level while it is intact
    std::vector<T> chain;                  // drain: chain[k] = sum of the k+1 latest-expiring
  };

  const T* leaf(int j) const {
    const Level& lv = level_[j];
    if (lv.phase == kEmpty) return nullptr;
    return lv.acc ? &*lv.acc : &lv.chain.back();
  }

  void touch(int j) {                      // mark the root path of leaf j dirty
    for (int k = (kLeaves + j) >> 1; k != 0 && !dirty_[k]; k >>= 1) dirty_[k] = true;
  }

  const T* child(int c) { return c >= kLeaves ? leaf(c - kLeaves) : (dirty_[c] ? clean(c) : node_[c]); }

  const T* clean(int k) {                  // k is an internal node, 1 <= k < 64
    const T* a = child(2 * k);
    const T* b = child(2 * k + 1);
    dirty_[k] = false;
    if (!a) return node_[k] = b;
    if (!b) return node_[k] = a;
    store_[k] = op_(*a, *b);
    return node_[k] = &*store_[k];
  }

  void clear(int j) {
    Level& lv = level_[j];
    lv.phase = kEmpty;
    lv.expiry.clear();
    lv.value.clear();
    lv.chain.clear();
    lv.acc.reset();
    occ_ &= ~(std::uint64_t{1} << j);
    touch(j);
    total_valid_ = false;
  }

  void flip(int j, std::uint64_t t) {      // the clock reached the centre of level j
    Level& lv = level_[j];
    const std::size_t n = lv.expiry.size();
    order_.clear();
    for (std::size_t i = 0; i < n; ++i)
      if (lv.expiry[i] > t) order_.push_back(static_cast<std::uint32_t>(i));
    const std::size_t g = order_.size();
    const std::size_t dropped = n - g;
    size_ -= dropped;
    if (g == 0) { clear(j); return; }
    std::sort(order_.begin(), order_.end(), [&lv](std::uint32_t a, std::uint32_t b) {
      return lv.expiry[a] > lv.expiry[b];                    // latest expiry first
    });
    // chain[k] = sum of the k+1 latest-expiring survivors.  When nothing was
    // dropped the full sum is acc, which stays in place until the first expiry.
    const std::size_t count = dropped == 0 ? g - 1 : g;
    lv.chain.clear();
    lv.chain.reserve(count);
    for (std::size_t k = 0; k < count; ++k) {
      const T& x = lv.value[order_[k]];
      if (k == 0) lv.chain.push_back(x); else lv.chain.push_back(op_(x, lv.chain.back()));
    }
    sorted_.clear();
    for (std::size_t k = 0; k < g; ++k) sorted_.push_back(lv.expiry[order_[k]]);
    lv.expiry.swap(sorted_);
    lv.value.clear();
    lv.phase = kDrain;
    lv.due = lv.expiry.back();
    if (dropped) {                                           // the level's value changed
      lv.acc.reset();
      touch(j);
      total_valid_ = false;
    }
  }

  void drain(int j, std::uint64_t t) {
    Level& lv = level_[j];
    const std::size_t live = static_cast<std::size_t>(
        std::partition_point(lv.expiry.begin(), lv.expiry.end(),
                             [t](std::uint64_t e) { return e > t; }) - lv.expiry.begin());
    size_ -= lv.expiry.size() - live;
    if (live == 0) { clear(j); return; }
    lv.expiry.erase(lv.expiry.begin() + static_cast<std::ptrdiff_t>(live), lv.expiry.end());
    lv.chain.erase(lv.chain.begin() + static_cast<std::ptrdiff_t>(live), lv.chain.end());   // live <= chain.size()
    lv.acc.reset();
    lv.due = lv.expiry.back();
    touch(j);
    total_valid_ = false;
  }

  Op op_;
  std::uint64_t now_;
  std::uint64_t occ_ = 0;                  // bitmask of non-empty levels
  std::uint64_t min_due_ = 0;              // meaningful only when occ_ != 0
  std::size_t size_ = 0;
  std::array<Level, kLeaves> level_;
  std::array<bool, kLeaves> dirty_;        // internal nodes 1..63
  std::array<const T*, kLeaves> node_;     // value of an internal node (may alias a child)
  std::array<std::optional<T>, kLeaves> store_;
  std::optional<T> own_total_;             // total grown additively by inserts
  const T* total_ = nullptr;               // cached total; aliases own_total_ or a tree value
  bool total_valid_ = true;
  std::vector<std::uint32_t> order_;       // scratch
  std::vector<std::uint64_t> sorted_;      // scratch
};

}  // namespace hourglass
