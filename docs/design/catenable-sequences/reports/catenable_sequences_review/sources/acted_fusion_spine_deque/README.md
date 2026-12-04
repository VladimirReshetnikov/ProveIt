# ActedFusionSpineDeque (AFSD): Unified Persistent Catenable Sequence

Synthesizes all five proposals in `ProveIt/docs/design/catenable-sequences`
(APFT, CDFR, Prism Sequences, SpineFingerTree, and FusionSpineDeque) to achieve:

- `push_left` / `push_right` / `pop_left` / `pop_right` : O(1) amortized
- `measure_all` / `reverse` / `apply_all` / `equals`    : O(1) worst-case
- `index(i)` / `query_range(l, r)` / `substring_equals` / `is_palindrome(l, r)` : O(log n / log log n) worst-case
- `concat(D1, D2)`                                      : O(log^(1/5) n) amortized

## Quick Verification

```bash
python3 test_acted_fusion_spine_deque.py
```
