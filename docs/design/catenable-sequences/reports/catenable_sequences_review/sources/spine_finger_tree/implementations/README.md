# SpineFingerTree — Haskell and Rust Implementations

Zero-dependency, purely functional implementations of **SpineFingerTree**
(a spine-bootstrapped measured catenable deque with O(log log min(n1, n2))
amortized catenation, O(1) equal-height catenation, O(1) amortized push/pop,
O(1) monoidal measure, and O(log min(i, n - i)) finger search).

## Haskell (`haskell/`)

Requires only GHC + `base`:

```bash
cd haskell
ghc -O2 -Wall Main.hs SpineFingerTree.hs -o test_sft && ./test_sft
```

## Rust (`rust/`)

Zero external crates, zero `unsafe`, thread-safe persistence via `Arc`:

```bash
cd rust
cargo run --release
```
