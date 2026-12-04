# Notes on "Important Results in Asymptotic Complexity From Hexagon" (snapshot 2 December 2026)

Read for one purpose: what the catalogue offers to the design of data structures, and what
the designs in `ProveIt/docs/design` already take from it.

## What was checked, and what was not

- The whole catalogue (24 pages) was read.
- Three records were opened on hexagonmath.org and compared with their catalogue entries:
  R07 (2611.00388v1), C06 (2612.00225v1) and R01 (2610.00221v1).  Title, contributor, model
  and stated bound agree in all three.  R01's record names its source framework as Alman and
  Vassilevska Williams, arXiv:2610.06783, the identifier that `docs/design` cites most often.
- Arithmetic in the catalogue that can be checked by hand was checked:
  2^(O(b/sqrt(log b))) = N^(O(1/sqrt(log log N))) for b = Theta(log N); 2/sqrt(3) = 1.15470;
  10161/8503 = 1.19499; (1 + sqrt 2)/2 = 1.20711; omega/sqrt(3) <= 1.299038 for
  omega <= 2.25.  No discrepancy.
- No proof, formalization or numerical certificate was examined.  The catalogue says the same
  of itself, and Hexagon does not referee its deposits.  Several entries (C01, C02, C03) claim
  results that would each be a landmark; nothing here confirms or disputes them.

## How independent the thirty entries are

The dependency table of section 8 is the most useful page.  Six entries (C12, C13, C16, C17,
C24, C28) import the counting theorem behind C01; five (C04, C06, C20, C21, C23) import
tensor-spectrum inputs; C09 imports C02.  An error in one of two or three inputs would remove
about half of the list.  A design that imports one of these entries inherits that exposure.

## Entries that bear on data structures

| Entry | What it offers | Status in `docs/design` |
| --- | --- | --- |
| C11, min-plus product in O(n^2.991627) | Any structure whose unit step is a min-plus product. Through the usual blocking it also gives min-plus convolution of length n in O(n^1.99582), which prices one monoid operation for capacity or offer curves (Remark 11 of the Escapement paper). | Used by BranchPath. The convolution consequence is not used elsewhere. |
| R01, R07 and the thin-product oracle behind them | Selected entries of a product below the classical trade-off. | The basis of the inner-product, weighted-product, range-join and string families (as AF-F14, AF-F16). |
| R07, the audit of conditional lower bounds | Says which set-disjointness trade-offs lost their support. | A design that claims to beat a conditional lower bound should now be compared with an unconditional one (cell-probe or semigroup model). The Hourglass and Escapement bounds are of the second kind and are not affected. |
| C06, linear circuits of N (log N)^(1/2+o(1)) gates for Kronecker powers of 2x2 matrices | By transposition the same size holds for the transposed map. Useful for batch transforms on the Boolean cube (zeta, Moebius, Walsh-Hadamard). It gives no update/query trade-off, because the circuits have unbounded depth. The depth-two lower bound N^((1+sqrt 2)/2), which is conditional, would force two-layer linear structures for the all-nonzero case to an average update plus query degree of order at least N^0.207. | Not used. `dynamic_hamming_shells` works on the same cube with different matrices. |
| C08, deterministic almost-linear matching and min-cost flow | A recompute-from-scratch baseline for dynamic matching and transport. For one edge update a single augmentation is already O(m), so no dynamic bound follows directly. | Not used. |

No consequence for data structures was found in C15, C17, C25 or C29.  The remaining entries
are lower bounds or algorithms with no evident data-structure reading.

## What the Escapement takes from the catalogue

Nothing as a hypothesis.  Its bounds count monoid operations and are unconditional.  The
catalogue enters in two remarks of the paper: C11 as the price of one operation in the min-plus
convolution monoid, stated as conditional on that deposit, and R07 as the reason to say
explicitly that the lower bounds used rest on no fine-grained hypothesis.

## Recent changes in `docs/design` (to 3 December 2026, commit 9ec5284a)

Since the Hourglass was written the directory gained the families catenable-sequences,
persistent-distributions, sparse-deviation-indexes and convex-regression, more entries under
persistent-collections and string-indexes, and the Hourglass itself, listed without a family.
Of the designs that state an imported bound, only BranchPath names a catalogue entry (C11).
Judging by the index README, none of the new designs treats expiring values, a ticking
clock, or the inverse-Ackermann range-product schemes, so the Escapement overlaps with the Hourglass only, which it extends.
