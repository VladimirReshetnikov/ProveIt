# Source manifest and priority boundary

Reviewed for this report dated December 3, 2026. Repository commits are pinned
so the comparisons can be checked independently of later edits.

## Supplied repositories

### Durable7

- Repository: https://github.com/VladimirReshetnikov/Durable7
- Commit: `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`
- `README.md`
- `docs/reference/data-structure-catalog.md`
- `docs/reviews/complexity-parity-remediation-status-2026-08-07.md`
- `src/Python/docs/api-notes.md`
- `src/Python/src/durable7/finger_tree/core.py`
- `src/Python/src/durable7/finger_tree/measured_sequence.py`
- `src/Python/src/durable7/finger_tree/bilateral_ancestral_deque.py`
- `src/Python/src/durable7/finger_tree/incremental_ancestor.py`
- `src/Python/src/durable7/finger_tree/contextual_rank_sequence.py`
- `docs/proposals/bilateral-ancestral-deque-2026-07-25.md`
- `docs/proposals/contextual-rank-sequence-2026-07-25.md`

The current ordinary catenable/reversible deque families use a lazy finger-tree
substrate. Their concatenation guarantee is logarithmic in the smaller
operand. The ancestry-interval deque has different bounds and explicitly
omits catenation; its optimal theoretical ancestor backend should not be
confused with the shipped Myers-based backend. The contextual sequence
already uses finite-state summaries, so finite summaries alone are not new.

### ProveIt

- Repository: https://github.com/VladimirReshetnikov/ProveIt
- Commit: `9037d5e2053b5c5bdd513cf559944b01fa79e938`
- `docs/design/README.md`
- `docs/design/persistent-collections/acted_persistent_finger_tree/paper/apft_paper.tex`
- `docs/design/persistent-collections/acted_persistent_finger_tree/src/apft.py`
- Other persistent-collection family entries were screened through the catalog.

APFT already provides uniform, potentially noninvertible monoid actions,
reversal, tagged summaries, and branching-safe memoized spines. Its explicit
future-work paragraph proposes positional arithmetic progressions and the
associated reversal algebra. FrameDeque credits that direction and adds a
completed positional moment construction on a constant-catenation substrate.

## Primary literature and documentation

1. Ralf Hinze and Ross Paterson, *Finger trees: a simple general-purpose data
   structure*, JFP 16(2), 197–217, 2006.
   https://www.staff.city.ac.uk/~ross/papers/FingerTree.html
   DOI: 10.1017/S0956796805005769.
   The author's correction explicitly warns that smart constructors can force
   recursive spines and invalidate the lazy complexity analysis.

2. Chris Okasaki, *Purely Functional Data Structures*, CMU-CS-96-177,
   September 1996. https://www.cs.cmu.edu/~rwh/students/okasaki.pdf
   Chapters 3 and 8; especially Section 8.5, Theorem 8.4, Figures 8.5–8.6.
   This is the actual five-segment catenable core used by the construction.

3. Chris Okasaki, *Catenable Double-Ended Queues*, ICFP 1997, 66–74.
   DOI: https://doi.org/10.1145/258948.258956
   Ordinary constant-amortized catenation and reversal are prior art.

4. Haim Kaplan and Robert E. Tarjan, *Purely functional, real-time deques with
   catenation*, JACM 46(5), 577–603, 1999.
   https://doi.org/10.1145/324133.324139
   Constant worst-case ordinary catenable-deque operations predate this work.

5. Haim Kaplan, Chris Okasaki, and Robert E. Tarjan, *Simple Confluently
   Persistent Catenable Lists*, SIAM J. Comput. 30(3), 965–977, 2000.
   https://doi.org/10.1137/S0097539798339430
   A distinct constant-amortized design; not a synonym for the five-segment core.

6. Gerth Stølting Brodal, Christos Makris, and Kostas Tsichlas, *Purely
   Functional Worst Case Constant Time Catenable Sorted Lists*, ESA 2006,
   172–183. https://www.cs.au.dk/~gerth/papers/esa06trees.pdf
   DOI: 10.1007/11841036_18.
   Constant-time join with logarithmic general search/update is also prior art;
   the paper explicitly separates that result from efficient split/finger access.

7. Jules Viennot, Arthur Wendling, Armaël Guéneau, and François Pottier,
   *Verified Purely Functional Catenable Real-Time Deques*, LMCS 22(4:16),
   November 5, 2026. https://lmcs.episciences.org/20020
   DOI: 10.46298/LMCS-22(4:16)2026.
   The paper distinguishes its constant-time OCaml implementation from its
   verified Rocq implementation, whose retained indices have different cost.

8. Juliette Ponsonnet and François Pottier, *Verified Persistent Catenable
   Deques*, JFLA 2026. https://iris-project.org/pdfs/2026-jfla-kot.pdf
   Formal correctness/cost work for the distinct KOT construction.

9. Antti Laaksonen, *Competitive Programmer's Handbook*, draft July 3, 2018,
   pp. 260–261, “Polynomial updates.” https://cses.fi/book/book.pdf
   Polynomial lazy updates and translated child coordinates are established.

10. CP Lang official `std.lazy` reference:
    https://cp-lang.org/docs/ref/std/lazy/
    `LazyTreap` documents positional tag splitting, composition, and mirroring.
    This is a related mutable sequence-tree interface, not the confluent
    constant-amortized catenable construction developed here.

## Exact scope of originality

The proposed contribution is the integration of flattened-coordinate actions,
division-free moment/residual summaries, normalized views outside shared shape
cells, and the persistence-aware cost argument for the implicit catenable core.
The finite-frame theorem extends the same representation discipline to periodic
and combined polynomial/periodic actions.

No claim is made that catenation, reversal, polynomial propagation, action
composition, or moment identities individually originated in this report. A
targeted search found no exact earlier instance of the whole interface and
bound, but this is not a complete priority proof.

No conditional new mathematics from ProveIt's theorem catalog is used. The
construction relies on standard ring identities and the classical cited
data-structure bounds. The reference code is newly written; the source
repositories were not modified or vendored into this package.
