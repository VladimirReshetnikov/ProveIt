# ActedFusionSpineDeque (AFSD) — Haskell and Rust Ports

Zero-dependency, purely functional / persistent implementations of **ActedFusionSpineDeque (AFSD)**:

- `push_left` / `push_right` / `pop_left` / `pop_right`: $O(1)$ amortized
- `measure_all` / `reverse` / `apply_all` / `equals_by_summary`: $O(1)$ worst-case
- `index` / `query_range` / `substring_equals` / `is_palindrome`: $O(\log n / \log\log n)$ worst-case
- `concat`: $O(\log^{1/5} n)$ amortized

Includes built-in `AffineSumMonoid` (affine action $x \mapsto ax + b$) and `CdfrFingerprintMonoid` (dual Mersenne-prime $P_1 = 2^{61}-1$, $P_2 = 2^{31}-1$ bidirectional polynomial fingerprints).

## Haskell (`haskell/`)

Requires only GHC + `base`:

```bash
cd haskell
ghc -O2 -Wall Main.hs ActedFusionSpineDeque.hs -o test_afsd && ./test_afsd
```

## Rust (`rust/`)

Zero external crates, zero `unsafe`, thread-safe persistence via `Arc` (with 512-bit constant-time SWAR `Bits512` arithmetic for `FusionRangeNode`):

```bash
cd rust
cargo test --release
cargo run --release
```
