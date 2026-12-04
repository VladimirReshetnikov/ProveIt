# SeamDeque

**Persistent catenable deques with conserved ancestry seams**

Research manuscript and executable reference artifact, prepared for Vladimir
Reshetnikov on December 3, 2026.

SeamDeque represents a sequence as a normalized sequence of **signed ancestry
intervals**, indexed by a reversible lazy Hinze–Paterson 2–3 finger tree. A
single interval can contain arbitrarily many elements and can grow at its
writable end, including when an update branches from a retained historical
version. Compatible adjacent intervals fuse by node-identity tests, without
reading or comparing their payloads.

The proposed contribution is this interval layer and its exact fragmentation
theorems. The outer finger-tree balancing, classical constant-time catenable
deques, and the ancestry algorithms are established prior work and are credited
in the paper. This package makes no claim of exhaustive publication priority.

## Main result

Let `n` be the logical element count and `b` the number of **logical piece
occurrences** in a version. Catenating two versions takes

```text
O(log(2 + min(b_A, b_B))) amortized time,
```

and performs **no ancestor query**. The logarithm is in the smaller piece count,
rather than the smaller element count of an ordinary element-leaf finger tree.
This is an asymptotic improvement when fragmentation is small. It is not a
claim that every catenation is constant-time.

`b` counts occurrences, even when several occurrences share the same physical
descriptor or ancestry nodes. For example, self-catenation can double `b`
without allocating any new payload vertices. Counting only distinct objects
would give an incorrect complexity bound.

For a nonempty version, define

```text
kappa = b - [first piece has sign -] - [last piece has sign +],
```

where `[condition]` is 1 when the condition holds and 0 otherwise. Set `kappa=0`
for the empty version. A `+` interval reads from its shallow base toward its
deep tail; a `-` interval reads the same path in reverse.

The paper proves:

- `0 <= kappa` and `b <= min(n, kappa + 2)`.
- Endpoint insertion and whole-sequence reversal preserve `kappa` exactly.
- Endpoint deletion and slicing cannot increase it.
- A split satisfies `kappa(left) + kappa(right) <= kappa(original)`, with an
  exact account of the possible decrease at an existing seam.
- Catenation satisfies `kappa(A ++ B) <= kappa(A) + kappa(B) + 2`, with an exact
  formula involving the two exterior signs and whether the joining pieces fuse.
- Every version generated from empty or one-piece inputs by endpoint
  operations, splitting, slicing, and reversal, **without catenation**, has
  at most two pieces. Retaining old versions and branching from them does not
  change this fact. Two arbitrarily long such histories therefore catenate in
  constant amortized time.

### Sharp rearrangement bounds

Partition a nonempty version into `p` nonempty contiguous fragments, reverse
any subset, permute them, and use each fragment exactly once. The maximum
possible increase in `kappa` is

```text
g(p) = min(2*(p - 1), p + 1),    p >= 1.
```

This bound is attained for every `p`. The result is about nonduplicating
rearrangements; importing old fragments or copying a fragment requires its own
catenation accounting.

An ordinary block move `A ++ B ++ C ++ D -> A ++ C ++ B ++ D`, with optional
reversal of either middle block, increases `kappa` by at most **3**. Empty
blocks are permitted. A subrange reversal increases it by at most **2**.
Consequently, from initial parameter `kappa_0`:

| Workload | Bound on the resulting piece count |
| --- | --- |
| `t` ordinary block moves | `b <= kappa_0 + 3*t + 2` |
| `t` subrange reversals | `b <= kappa_0 + 2*t + 2` |
| `t` arbitrary rearrangements of at most four fragments | `b <= kappa_0 + 5*t + 2` |

Arbitrary endpoint operations, whole reversals, and slices may be interspersed.
The operation-count example retains both exterior fragments and does not add
pieces through endpoint insertion; for that particular example, starting from
one piece, the sharper count is `b <= 3*t + 1`.

## What the implementation guarantees

The core and tests require **Python 3.10 or newer** and have no third-party
dependencies. The reference code is sequential; it does not provide a
thread-safe allocator or bounded-latency memory management.

The outer finger tree has shared memoized suspensions, exact cached weight and
piece count, deferred middle removal, and orientation handles at both the tree
and internal-node levels. All public roots are evaluated. Reversal, size,
piece count, and reading either endpoint take constant structural time.
Weighted queries and splits have amortized bounds because they can evaluate
previously deferred work.

The ancestry provider matters:

| Provider | Included? | Exact scope |
| --- | --- | --- |
| Myers parent-and-jump links | **Yes** | Constant link work for a fresh node; logarithmic ancestor queries in historical depth, hence `O(log(2+M))` for `M` published vertices. General indexing, splitting, and shallow-end deletion retain this query term. |
| Directly indexed imported paths | **Yes** | A bulk import allocates and indexes its path in linear time. Queries that stay within that original path use direct indexing. Splitting, slicing, reversal, and deletion preserve this regime. Newly appended branch vertices use Myers links; direct access resumes when a query reaches an indexed prefix. |
| Alstrup–Holm constant-time incremental ancestry | **No** | A separately stated theoretical instantiation of the provider contract. It gives the stronger positional theorem; the Python code does not implement or benchmark it. |

Here `M` describes retained historical ancestry, not merely the current
sequence length. With provider costs `U(M)` for a fresh leaf and `Q(M)` for
an ancestor query, the parameterized bounds are:

| Operation | Time |
| --- | --- |
| Length, piece count, front, back, whole reverse | `O(1)` |
| Push at either end | `O(1 + U(M))` amortized |
| Pop at either end | `O(1 + Q(M))` amortized; at most one ancestor query |
| Catenate `A`, `B` | `O(log(2 + min(b_A,b_B)))` amortized; no ancestor query |
| Index or rank split | `O(log(2+b) + Q(M))` amortized; at most one query |
| Contiguous slice | `O(log(2+b) + Q(M))` amortized; at most two queries |
| Enumerate | `O(n)` time |

The core uses Python integers; the paper's unit-cost model assumes lengths and
indices fit the machine-word model stated there. `len(SeamDeque)` is limited by
Python's `sys.maxsize`. The backbone's direct metadata functions can represent
larger shared sequences. Extremely deep compressed trees may exceed Python's
recursion limit. Historical paths can retain data outside a current slice;
this is not a live-elements-only space bound. General arbitrary monoidal
measurement is not part of the supplied API. A fixed-size group-summary
extension is discussed and proved algebraically in the paper, but is not
implemented here.

## Run the example

From the extracted package root:

```bash
python3 code/demo.py
```

The example exercises historical branching, signed reversal, split/rejoin,
catenation, direct indexed-path lookup, and shared self-catenation. It prints
element counts, logical piece counts, `kappa`, interval signs and lengths,
and structural counters.

To use the classes interactively, start Python from `code/`, or add that
directory to your module search path:

```python
from seam_deque import SeamDeque

q = SeamDeque.empty()
for value in range(10000):
    q = q.push_right(value)

branch = q.slice(100, 9900).reverse().push_left(-1)
assert q.pieces == 1 and branch.pieces <= 2
assert q.front() == 0 and q.back() == 9999  # old snapshot is unchanged

joined = q.concat(branch)
left, right = joined.split_at(7777)
restored = left.concat(right)
assert restored.describe_pieces() == joined.describe_pieces()

source = SeamDeque.from_values(range(100000), indexed=True)
view = source.slice(1000, 90000).reverse()
assert view[12345] == 89999 - 12345
```

Indices are zero based. `split_at(k)` accepts `0 <= k <= len(q)` and
`slice(start, stop)` uses a half-open interval. Negative Python-style indices
are intentionally not accepted. `pop_left()` returns `(value, rest)`;
`pop_right()` returns `(rest, value)`. Operations return new versions and leave
their inputs usable. `describe_pieces()` reports `(sign, length)` pairs.

## Reproduce the checks and measurements

Run these commands from the extracted package root:

```bash
python3 code/verify.py --output results/verification.json
python3 code/verify_backbone.py --output results/backbone_verification.json
python3 code/benchmark.py --no-plots
```

The included integration report records **337,572 passed assertions**, with
seed `20261203`, including 9,000 mixed persistent operations, 3,500 endpoint
operations branching from retained snapshots, 836 exhaustive all-rank cuts,
14,000 ancestry comparisons against naive parent walks, sharpness witnesses,
and ancestor-query budget checks. Payloads whose equality operation raises
are used to verify that fusion relies on ancestry identity rather than value
comparison. A shared self-catenation example reaches 2,097,152 logical piece
occurrences using only two distinct payload vertices.

The independent backbone report includes 4,160 exhaustive small checks,
6,000 randomized persistent operations, 4,643 weighted splits, repeated
branching views, public-root evaluation checks, and access to a shared tree
with `2**91` logical atoms. Two thousand lookups through evaluated ordinary
and reversed trees allocate no cells, internal nodes, or orientation refs.

Optional verifier controls:

```bash
python3 code/verify.py --seed 20261203 --random-operations 9000
```

`benchmark.py` measures deterministic **operation counts**, not elapsed-time
superiority. It compares an element-leaf tree with SeamDeque using the same
outer implementation and fully evaluates inputs before the measured joins.
It writes CSV and JSON reports into `results/`. Controls are:

```bash
python3 code/benchmark.py --max-power 18 --edits 1024 --no-plots
```

For example, the recorded one-piece catenations use five tree inspections
and one new tree cell at every tested size from 256 through 262,144 elements.
These measurements illustrate the representation's parameter dependence;
they do not prove a wall-clock speedup or a lower bound for every finger-tree
implementation.

To regenerate the plots as well, install Matplotlib and omit `--no-plots`.
The pre-generated figure PDF is included, so compiling the paper does not
require Matplotlib.

## Build the paper

The included helper uses local resources only, preferring Tectonic with
`--only-cached` when it is installed:

```bash
python3 build_paper.py
```

Alternatively, with a suitable TeX Live installation and `latexmk`:

```bash
python3 build_paper.py --engine latexmk
```

The paper uses the included `bibliography.tex`, `results/paper_stats.tex`, and
`results/operation_counts.pdf`. An equivalent `references.bib` is also supplied.
No bibliography service or network lookup is needed during compilation.

## File map

| File | Purpose |
| --- | --- |
| `paper.pdf` | Compiled research paper, proofs, comparisons, limitations, and further research questions |
| `paper.tex` | Complete LaTeX source |
| `bibliography.tex`, `references.bib` | Offline references |
| `build_paper.py` | Local-only PDF build helper |
| `SOURCES.md` | Pinned repository snapshots, primary-source mapping, and novelty boundaries |
| `provenance.json` | Machine-readable research, implementation, and environment metadata |
| `SHA256SUMS.txt` | Checksums of the delivered files, excluding the checksum file itself |
| `code/seam_deque.py` | Signed intervals, Myers and indexed-path providers, normalization, and public deque API |
| `code/finger_tree.py` | Reversible lazy measured outer backbone and diagnostics |
| `code/demo.py` | Executable usage example |
| `code/verify.py` | Integration, algebra, invariants, sharpness, and query-budget checks |
| `code/verify_backbone.py` | Independent outer-tree differential and replay checks |
| `code/benchmark.py` | Reproducible structural counters and optional plotting |
| `results/verification.json` | Recorded integration results: 337,572 assertions |
| `results/backbone_verification.json` | Recorded independent backbone checks |
| `results/benchmark.json` | Combined operation-count report |
| `results/catenation_counts.csv` | Comparison at increasing element count and fixed fragmentation |
| `results/myers_counts.csv` | Explicit dynamic ancestor-query work |
| `results/fragmentation_counts.csv` | Piece growth under repeated block rearrangements |
| `results/operation_counts.pdf`, `results/operation_counts.png` | Generated figures |
| `results/paper_stats.tex` | Verification counts imported by the paper |

The executable checks support the implementation. They are not a
machine-checked proof of the asymptotic theorems. The mathematical claims
rest on the paper's proofs and the clearly separated backbone and ancestry
provider contracts.
