# DirectSparseDeque (DSD)

Fully persistent catenable deque with strictly O(1) worst-case indexing, arbitrary non-commutative monoidal range queries, palindrome checks, and substring equality, trading polylog updates for O(sqrt(n) log n) persistent structural edits (generalizing to O(n^(1/d) log n) for any constant height d >= 2).

## Complexity Summary (d = 2)
- `index` / `query_range` / `is_palindrome` / `substring_equals`: O(1) worst-case
- `measure_all` / `reverse` / `apply_all` / `equals_by_summary`: O(1) worst-case
- `push_left` / `push_right` / `pop_left` / `pop_right` / `concat` / `split_at` / `apply_range` / `reverse_range`: O(sqrt(n) log n)

## Verification
```bash
python3 test_direct_sparse_deque.py
```
