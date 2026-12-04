# A Persistent Index for Substring Equality under Renaming

Research artifact prepared for Vladimir Reshetnikov, December 3, 2026.

**Start with [paper.pdf](paper.pdf).** The complete editable source is
[paper.tex](paper.tex), with included sections in the sections directory.
The proposed data structure is a **persistent renaming index** for arbitrary
windows of fixed-length token sequences edited by substitutions.

It compares parameter symbols up to a consistent bijection while keeping
literal tokens fixed. Any historical version can be queried or used as the
parent of a new edit.

## Main result

Let n be the sequence length, m the query-window length, and U the number of
retained substitutions. Logarithms below mean log(n+2) in small cases.

| Operation | Worst-case time | Meaning |
|---|---:|---|
| Build one root | O(n log n) | Exact representation |
| Fork or retain a handle | O(1) | Full persistence |
| Substitute one token | O(log² n) | Exact update; O(log² n) fresh nodes |
| Compare two arbitrary windows | O(log² n) | One-sided Monte Carlo |
| Compare complete versions | O(1) | One-sided Monte Carlo |
| Count distinct parameters in a window | O(log² n) | Exact |
| Capped parameterized LCE | O(log² n log(m+2)) | Monte Carlo; collisions can overestimate |
| Extract a nonmatch obstruction | O(log² n log(m+2)) | Always valid when returned |
| Verify an obstruction | O(log n) | At most four actual token reads |
| Extract a window | O(m+log n) | Exact traversal |

History space is O(n log n + U log² n), plus stored handles and outputs.
A refined window-query bound is O(log(n+2)+log²(m+1)).

The comparison advantage is explicit: a direct successful renaming scan
examines Θ(m) tokens; this index compares the windows in O(log² n), at the
cost of additional indexing space and update work. It does not claim to
dominate static parameterized suffix trees or all small-alphabet methods.

## Correctness boundaries

- Equivalent windows always have matching fingerprints.
- Unequal fingerprints prove a nonmatch.
- Equal fingerprints may be collisions; they are not exact positive certificates.
- Every returned negative certificate is exact even if other comparisons collide.
- Token updates, version persistence, and diversity counts are exact.
- Production hashing uses two independent bases modulo 2^61−1. The paper
  specifies the random-base/input model and error probability.
- Arbitrary insertions, deletions, splices, and scope-aware programming-language
  alpha equivalence are outside the implemented interface.
- An exact positive mapping scan is supplied. Its expected linear cost assumes
  constant-cost dictionary operations; Python integer hashing is not a
  randomized guarantee against adversarial labels.

## What is included

| Path | Contents |
|---|---|
| paper.tex; sections/ | Complete LaTeX manuscript and bibliography |
| paper.pdf | Compiled research paper |
| figures/ | Vector PDF figures and PNG previews |
| code/parametric_windows.py | Immutable AVL reference implementation |
| code/verify.py | Eleven behavioral and structural test groups |
| code/check_lemmas.py | Independent exhaustive mathematical checks |
| code/scaling.py | Structural-work experiment with 64 branches per size |
| code/*results.json; code/scaling_results.csv | Recorded implementation evidence |
| results/lemma_checks.json | Recorded independent lemma/collision checks |
| code/make_figures.py | Rebuild figures from explicit geometry and CSV data |
| code/build_pdf.py | Rebuild PDF using installed TeX Live |
| notes/ | Repository review, literature review, and resolved audit findings |
| MANIFEST.sha256 | SHA-256 hashes of the packaged files |

## Run the reference example and checks

The data structure and checks require Python 3.10+ and the standard library.

~~~sh
cd code
python3 verify.py
python3 scaling.py
cd ..
python3 code/check_lemmas.py > results/lemma_checks.json
~~~

The recorded verification run passes all eleven groups, including 2,500
arbitrary-parent edits, 31,916 window-pair checks, and 15,386 exact certificates.
The independent checker deliberately exercises tiny-field collisions; the
suite also constructs a collision in the actual two-base representation.

See [code/README.md](code/README.md) for API examples and implementation details.

## Build the paper

The supplied vector figures let the paper compile without Matplotlib.

~~~sh
python3 code/build_pdf.py paper.tex --passes 3
~~~

On a configured TeX Live installation, running pdfLaTeX on paper.tex three
times is also sufficient. The helper uses only installed resources and can
create local format/font-map caches when the host TeX installation is
incompletely configured. It performs no package downloads.

To regenerate the figures, install Matplotlib in your Python environment and run:

~~~sh
python3 code/make_figures.py
~~~

## Claim status and attribution

The implemented core realizes the single-substitution interface. The atomic
batch bound O(k log(1+n/k) log(n+2)) and first-occurrence reporting augmentation
are theoretical extensions, not implemented batch APIs.

Baker's predecessor encoding, streaming predecessor fingerprints,
ForkDistinct's K=1 local-change fact, balanced range trees, AVL path copying,
and join-based bulk map operations are credited explicitly. The proposed
contribution is the persistent boundary-normalized window construction and
its certificate/batch consequences. The supplied repository snapshots and
literature search are recorded in notes. The review establishes no worldwide
publication-priority claim.

The paper contains handwritten proofs and executable finite evidence, not a
machine-checked formalization. Structural counts are not wall-clock speedup
claims. Upstream papers and code are cited and linked rather than repackaged.

