# LogLogFusionDeque (LLFD)

Parametric buffered fully persistent acted fusion-spine deque with branching factor B = Theta(log log n) (default B = 4 -> single 64-bit native SWAR FusionRangeNode).

## Complexity Summary
- `push_left` / `push_right` / `pop_left` / `pop_right`: O(1) amortized (persistent, via 2-3 finger buffers)
- `measure_all` / `reverse` / `apply_all` / `equals_by_summary`: O(1) worst-case
- `concat`: O(B + log log n) = O(log log n) amortized
- `index` / `query_range` / `is_palindrome` / `substring_equals`: O(log n / log B) = O(log n / log log log n) worst-case
- `split_at` / `apply_range` / `reverse_range`: O(B log n / log B) = O(log n * log log n / log log log n) worst-case

## Verification
```bash
python3 test_loglog_fusion_deque.py
```
