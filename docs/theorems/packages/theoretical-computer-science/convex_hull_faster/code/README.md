# High-Dimensional Convex Hull Implementation

Python reference implementation of the high-dimensional convex hull algorithms analyzed in the accompanying papers:

- **Output-Sensitive Extreme-Point Enumeration** (`extract_extreme_points`): Clarkson's algorithm using an LP oracle (HiGHS via `scipy.optimize.linprog`) with Farkas separating hyperplanes and lexicographic tie-breaking.
- **Convex-Hull Membership & Carathéodory Representation** (`caratheodory_membership`): returns either a verified separating hyperplane or an explicit convex combination supported on at most `d + 1` points via SVD support-reduction pivots.
- **Optimal-Batch Rectangular-MM Gift Wrapping** (`batched_gift_wrapping`): translates an interior centroid to the origin, computes an initial simplicial facet in `O(h d^2)` time, and runs BFS over the facet-adjacency graph using batched `(2b x d) @ (d x h)` rectangular matrix multiplications and `O(d^2)` Sherman–Morrison inverse-basis updates.

## Requirements

- Python 3.9+
- `numpy`
- `scipy`

## Usage & Verification

```bash
python3 test_convex_hull.py
```

The test suite verifies exact vertex and facet equality against `scipy.spatial.ConvexHull` across dimensions `d = 2, 3, 4, 5, 6`, tests Carathéodory support reduction, and benchmarks batched vs. unbatched Gift Wrapping.
