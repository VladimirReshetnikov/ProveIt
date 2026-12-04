// Differential test and wall-clock benchmark for hourglass.hpp.
//
//   g++ -O2 -std=c++17 -o bench bench.cpp
//   ./bench test          randomized comparison against a brute-force oracle
//   ./bench bench         CSV: monoid,workload,w,structure,ns_per_item,ops_per_item,mean_live,sink
//
// The benchmark runs the steady-state loop of the paper's experiments: one
// arrival per tick, a query after every insert and after every clock advance.

#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <functional>
#include <optional>
#include <queue>
#include <random>
#include <string>
#include <utility>
#include <vector>

#include "hourglass.hpp"

static std::uint64_t g_ops = 0;      // monoid operations performed

// ---- monoids -----------------------------------------------------------

struct MaxOp {
  std::uint64_t operator()(const std::uint64_t& a, const std::uint64_t& b) const {
    ++g_ops;
    return a > b ? a : b;
  }
};

struct SumOp {                        // not idempotent: catches double counting
  std::uint64_t operator()(const std::uint64_t& a, const std::uint64_t& b) const {
    ++g_ops;
    return a + b;
  }
};

// A HyperLogLog-style sketch: 4096 one-byte registers, merged by element-wise maximum.
struct Sketch {
  std::array<std::uint8_t, 4096> r;
  bool operator==(const Sketch& o) const { return r == o.r; }
};

struct SketchOp {
  Sketch operator()(const Sketch& a, const Sketch& b) const {
    ++g_ops;
    Sketch c;
    for (std::size_t i = 0; i < c.r.size(); ++i) c.r[i] = a.r[i] > b.r[i] ? a.r[i] : b.r[i];
    return c;
  }
};

// The k largest values of a multiset (k = 32), merged by a sorted merge.
struct TopK {
  std::uint32_t n;
  std::array<std::uint64_t, 32> v;       // v[0] >= v[1] >= ... >= v[n-1]
  bool operator==(const TopK& o) const {
    return n == o.n && std::equal(v.begin(), v.begin() + n, o.v.begin());
  }
};

struct TopKOp {
  TopK operator()(const TopK& a, const TopK& b) const {
    ++g_ops;
    TopK c;
    std::uint32_t i = 0, j = 0, k = 0;
    while (k < 32 && (i < a.n || j < b.n)) {
      if (j == b.n || (i < a.n && a.v[i] >= b.v[j])) c.v[k++] = a.v[i++];
      else c.v[k++] = b.v[j++];
    }
    c.n = k;
    for (; k < 32; ++k) c.v[k] = 0;
    return c;
  }
};

// ---- baseline: tournament tree over item slots (FlatFAT layout) -------

template <class T, class Op>
class SlotTree {
 public:
  explicit SlotTree(std::size_t capacity, Op op = Op()) : op_(op) {
    cap_ = 1;
    while (cap_ < capacity) cap_ *= 2;
    val_.resize(2 * cap_);
    has_.assign(2 * cap_, 0);
    for (std::size_t i = cap_; i-- > 0;) free_.push_back(static_cast<std::uint32_t>(i));
  }
  void insert(const T& value, std::uint64_t expiry) {
    if (free_.empty()) throw std::runtime_error("SlotTree capacity exceeded");
    const std::uint32_t s = free_.back();
    free_.pop_back();
    val_[cap_ + s] = value;
    has_[cap_ + s] = 1;
    repair(s);
    heap_.push({expiry, s});
  }
  void advance(std::uint64_t t) {
    while (!heap_.empty() && heap_.top().first <= t) {
      const std::uint32_t s = heap_.top().second;
      heap_.pop();
      has_[cap_ + s] = 0;
      repair(s);
      free_.push_back(s);
    }
  }
  const T* query() const { return has_[1] ? &val_[1] : nullptr; }
  std::size_t size() const { return heap_.size(); }

 private:
  void repair(std::uint32_t s) {
    for (std::size_t k = (cap_ + s) >> 1; k != 0; k >>= 1) {
      const std::size_t a = 2 * k, b = 2 * k + 1;
      if (has_[a] && has_[b]) { val_[k] = op_(val_[a], val_[b]); has_[k] = 1; }
      else if (has_[a]) { val_[k] = val_[a]; has_[k] = 1; }
      else if (has_[b]) { val_[k] = val_[b]; has_[k] = 1; }
      else has_[k] = 0;
    }
  }
  using Entry = std::pair<std::uint64_t, std::uint32_t>;
  Op op_;
  std::size_t cap_;
  std::vector<T> val_;
  std::vector<std::uint8_t> has_;
  std::vector<std::uint32_t> free_;
  std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>> heap_;
};

// ---- workloads ----------------------------------------------------------

using Rng = std::mt19937_64;

static std::uint64_t lifetime(const std::string& kind, std::uint64_t w, Rng& rng) {
  if (kind == "fifo") return w;
  if (kind == "uniform") return 1 + rng() % (2 * w);
  if (kind == "loguniform") {
    const double top = std::log2(4.0 * static_cast<double>(w));
    const double u = static_cast<double>(rng() >> 11) * (1.0 / 9007199254740992.0);
    const double v = std::pow(2.0, u * top);
    return v < 1.0 ? 1 : static_cast<std::uint64_t>(v);
  }
  if (kind == "mixed") {
    switch (rng() % 6) {
      case 0: return 1;
      case 1: return 2 + rng() % 3;
      case 2: return w;
      case 3: return 7 * w + 1;
      default: return 1 + rng() % (50 * w);
    }
  }
  throw std::runtime_error("unknown workload");
}

static std::uint64_t make_u64(Rng& rng) { return rng() >> 8; }

static Sketch make_sketch(Rng& rng) {   // the sketch of a single element
  Sketch s;
  s.r.fill(0);
  const std::uint64_t h = rng();
  s.r[h & 4095] = static_cast<std::uint8_t>(1 + __builtin_ctzll((h >> 12) | (std::uint64_t{1} << 51)));
  return s;
}

static TopK make_topk(Rng& rng) {
  TopK s{};
  s.n = 1;
  s.v[0] = rng() >> 8;
  return s;
}

// ---- differential test ---------------------------------------------------

template <class T, class Op, class Make>
static void differential(const std::string& kind, std::uint64_t w, std::uint64_t start, int steps,
                         std::uint64_t seed, Make make) {
  Rng rng(seed);
  Op op;
  hourglass::Hourglass<T, Op> hg(op, start);
  SlotTree<T, Op> st(1 << 16, op);
  std::vector<std::pair<std::uint64_t, T>> ref;
  std::uint64_t now = start;
  for (int i = 0; i < steps; ++i) {
    const std::uint64_t r = rng() % 100;
    if (r < 55) {
      const T x = make(rng);
      const std::uint64_t e = now + lifetime(kind, w, rng);
      hg.insert(x, e);
      st.insert(x, e);
      ref.push_back({e, x});
    } else if (r < 90) {
      std::uint64_t jump = rng() % 4;
      if (rng() % 50 == 0) jump = rng() % (40 * w + 2);     // bulk expiry
      now += jump;
      hg.advance(now);
      st.advance(now);
      std::size_t keep = 0;
      for (std::size_t k = 0; k < ref.size(); ++k)
        if (ref[k].first > now) ref[keep++] = ref[k];
      ref.resize(keep);
    }
    std::optional<T> want;
    for (const auto& it : ref) want = want ? op(*want, it.second) : it.second;
    const T* got = hg.query();
    const T* got2 = st.query();
    const bool ok = (want.has_value() == (got != nullptr)) && (!want || *want == *got) &&
                    (want.has_value() == (got2 != nullptr)) && (!want || *want == *got2) &&
                    hg.size() == ref.size();
    if (!ok) {
      std::printf("MISMATCH kind=%s w=%llu seed=%llu step=%d\n", kind.c_str(),
                  static_cast<unsigned long long>(w), static_cast<unsigned long long>(seed), i);
      std::exit(1);
    }
  }
}

static int run_tests() {
  int runs = 0;
  std::uint64_t seed = 1;
  for (const char* kind : {"fifo", "uniform", "loguniform", "mixed"})
    for (std::uint64_t w : {1ull, 5ull, 64ull, 1000ull, 1000000ull})
      for (std::uint64_t start : {0ull, 1ull, (1ull << 20) - 3, (1ull << 40) + 12345, (1ull << 62) - 17}) {
        differential<std::uint64_t, SumOp>(kind, w, start, 1500, seed++, make_u64);
        differential<std::uint64_t, MaxOp>(kind, w, start, 1500, seed++, make_u64);
        runs += 2;
      }
  for (const char* kind : {"uniform", "mixed"})
    for (std::uint64_t w : {5ull, 300ull}) {
      differential<Sketch, SketchOp>(kind, w, 987654321, 600, seed++, make_sketch);
      ++runs;
    }
  for (const char* kind : {"fifo", "uniform", "loguniform", "mixed"})
    for (std::uint64_t w : {5ull, 300ull, 5000ull}) {
      differential<TopK, TopKOp>(kind, w, 987654321, 1500, seed++, make_topk);
      ++runs;
    }
  std::printf("%d differential runs passed\n", runs);
  return 0;
}

// ---- benchmark -------------------------------------------------------------

template <class S, class T, class Make>
static void steady(S& s, const std::string& monoid, const std::string& kind, std::uint64_t w,
                   const char* name, std::uint64_t measure, Make make) {
  Rng rng(12345);
  std::uint64_t now = (1ull << 40) + 987654321;
  const std::uint64_t warm = 4 * w;
  std::uint64_t live_sum = 0, ops0 = 0;
  std::uint64_t sink = 0;
  std::chrono::steady_clock::time_point t0;
  for (std::uint64_t i = 0; i < warm + measure; ++i) {
    if (i == warm) { ops0 = g_ops; t0 = std::chrono::steady_clock::now(); }
    const T x = make(rng);
    s.insert(x, now + lifetime(kind, w, rng));
    const T* q = s.query();
    sink += q ? reinterpret_cast<const unsigned char*>(q)[0] : 0;
    ++now;
    s.advance(now);
    q = s.query();
    sink += q ? reinterpret_cast<const unsigned char*>(q)[0] : 0;
    if (i >= warm) live_sum += s.size();
  }
  const double ns = std::chrono::duration<double, std::nano>(std::chrono::steady_clock::now() - t0).count();
  std::printf("%s,%s,%llu,%s,%.1f,%.2f,%.0f,%llu\n", monoid.c_str(), kind.c_str(),
              static_cast<unsigned long long>(w), name, ns / static_cast<double>(measure),
              static_cast<double>(g_ops - ops0) / static_cast<double>(measure),
              static_cast<double>(live_sum) / static_cast<double>(measure),
              static_cast<unsigned long long>(sink % 10));
  std::fflush(stdout);
}

static int run_bench() {
  std::printf("monoid,workload,w,structure,ns_per_item,ops_per_item,mean_live,sink\n");
  for (const char* kind : {"fifo", "uniform", "loguniform"}) {
    for (int e : {8, 10, 12, 14, 16, 18, 20}) {
      const std::uint64_t w = 1ull << e;
      const std::uint64_t measure = std::max<std::uint64_t>(2 * w, 1ull << 19);
      {
        hourglass::Hourglass<std::uint64_t, MaxOp> hg(MaxOp(), (1ull << 40) + 987654321);
        steady<decltype(hg), std::uint64_t>(hg, "max64", kind, w, "hourglass", measure, make_u64);
      }
      {
        SlotTree<std::uint64_t, MaxOp> st(2 * w);
        steady<decltype(st), std::uint64_t>(st, "max64", kind, w, "slot_tree", measure, make_u64);
      }
    }
    for (int e : {8, 10, 12, 14, 16, 18, 20}) {
      const std::uint64_t w = 1ull << e;
      const std::uint64_t measure = std::max<std::uint64_t>(2 * w, 1ull << 18);
      {
        hourglass::Hourglass<TopK, TopKOp> hg(TopKOp(), (1ull << 40) + 987654321);
        steady<decltype(hg), TopK>(hg, "top32", kind, w, "hourglass", measure, make_topk);
      }
      {
        SlotTree<TopK, TopKOp> st(2 * w);
        steady<decltype(st), TopK>(st, "top32", kind, w, "slot_tree", measure, make_topk);
      }
    }
    for (int e : {8, 10, 12, 14, 16}) {
      const std::uint64_t w = 1ull << e;
      const std::uint64_t measure = std::max<std::uint64_t>(2 * w, 1ull << 15);
      {
        hourglass::Hourglass<Sketch, SketchOp> hg(SketchOp(), (1ull << 40) + 987654321);
        steady<decltype(hg), Sketch>(hg, "sketch4096", kind, w, "hourglass", measure, make_sketch);
      }
      {
        SlotTree<Sketch, SketchOp> st(2 * w);
        steady<decltype(st), Sketch>(st, "sketch4096", kind, w, "slot_tree", measure, make_sketch);
      }
    }
  }
  return 0;
}

int main(int argc, char** argv) {
  if (argc == 2 && std::strcmp(argv[1], "test") == 0) return run_tests();
  if (argc == 2 && std::strcmp(argv[1], "bench") == 0) return run_bench();
  std::fprintf(stderr, "usage: %s test|bench\n", argv[0]);
  return 2;
}
