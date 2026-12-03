# Review notes: `Analysis/GeneralizedRiemannHypothesis`

Reviewed copy: `VladimirReshetnikov/ProveIt`, directory
`Analysis/GeneralizedRiemannHypothesis`, commit
`7dbfc69858fadd44560ccd086ac534d94f35d174` (2026-12-02 16:29:28 -0800,
"Connect the actual monic scalar norm to the prime product formula").
1,742 files, 149 MB in the sparse checkout. Review date: 2 December 2026.

## 1. What the directory is

- **`Article/`**: *Beyond the Riemann hypothesis for Dirichlet L-functions:
  consequences, transfers and limits*, 1,140 pages, merged from 242 delivered
  research reports (25 to 27 November 2026). 30 sections in six parts,
  1,517 theorems, propositions, corollaries and lemmas. Each result carries
  one of three marks: *unconditional*, *uses Dirichlet GRH*, or *reduction;
  the target estimate is open*.
- **Input.** RH for zeta and GRH for all Dirichlet L-functions, in the form
  stated by the external Lean development `lsernau/grh-lean` at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`. The article takes this as
  given; `src:thm:dgrh` states it and lists what it does not cover (Hecke
  characters of other fields, Artin representations of dimension above one,
  nonabelian Dedekind zeta functions, automorphic L-functions, orders of
  zeros).
- **`Lean/`**: `GRHArticle` (439 `.lean` files in `SingularModuli`,
  `ProgressionFree`, `ClassGroups`) formalizes parts of the article;
  `Lean/grh` and `vendor/grh-lean` hold the upstream proof.
- **`docs/`**: `guide/` (an exposition, `riemann.pdf`, with audit notes),
  `proposals/` (three simplification proposals), `incoming/` (137 archives).

## 2. What was read, and how closely

| Item | Depth |
|---|---|
| Top-level `README.md`, `Article/README.md` | in full |
| `Lean/README.md` | first third (singular moduli, start of progression-free) |
| `docs/guide/README.md` | opening |
| `sections/abstract.tex`, `intro.tex` | abstract in full; introduction through most of the guide table |
| `sections/src.tex` | the input theorem and its scope (first 75 lines) |
| `sections/dir.tex` | outline, `dir:thm:published`, open questions |
| `sections/zfg.tex` | setup and duality, square and power frequencies with proofs, open questions; other subsections by heading |
| `sections/fil.tex` | `fil:thm:meanbound` with proof |
| Open-question lists | `cls`, `prd`, `gpi`, `zfg`, `lih`, `zer`, `eul`, `fil`, `gra`, `grw`, `gpp` (some truncated) |
| Everything else (about 95% of the article, all Lean sources, the upstream proof) | not read |

Nothing was built: neither the PDF nor the Lean packages. A text search
finds no occurrence of `sorry` in the 439 files under `Lean/GRHArticle`;
that is a string search, not a build.

This is a review of organisation and of the parts listed above. It says
nothing about the correctness of the input theorem or of the sections not
read.

## 3. Comments

1. **The article's own disclaimer is accurate and important.** Its README
   says "The article is a merge, not a review", that nothing was recomputed,
   and that the claims were not independently checked. With 1,517 results,
   395 of them conditional on an external formal proof, the practical
   question for a reader is which results have had a second look. The Lean
   README answers this for three topics. There is no corresponding table for
   the rest.
2. **Status counts.** In the table of `Article/README.md` the row `cmp`
   lists 128 results and 129 unconditional marks, and `src` lists 6 results
   with marks summing to 7. The note under the table explains why marks need
   not add up to the first column (unmarked lemmas), but not how they can
   exceed it. Probably a heading with a mark that the result counter does
   not count, or two marks in one heading.
3. **Label prefixes do not follow sections.** `prd.tex` defines 150 labels
   with prefix `dir:` and 6 with `prd:`; `cls.tex` has 14 `dir:` labels;
   `zfg.tex` has 11 `rec:` and 3 `fil:` labels; `cost.tex` has `tors:`,
   `spn:` and `cost:`. The provenance tables make this traceable, but a
   citation such as `dir:thm:entropy` sends the reader to the wrong file.
4. **`zfg:lem:stable137` is qualitative, and the rate matters.** The lemma
   says that frequency triples near (1,3,7) have a cancelling measure of
   length 1/2 + eta. Computation (Check 3 of `verification/verify.py`) shows
   how slowly eta tends to 0: for the pair (1, 3+e) the excess is about
   0.139, 0.077, 0.037, 0.017 at e = 1e-1 ... 1e-4, roughly e^(1/3), and for
   four frequencies with mixed signs it is still 0.128 at e = 1e-4. On the
   other side, (1, 3-e) costs only e/(8-2e). So `zfg:thm:longsq`(ii)
   (the constant 21/62) is reached extremely slowly, and the rounding
   direction in its proof matters for any quantitative version. The same
   caveat applies to my Theorem 1.1.
5. **`zfg:thm:longsq` can be improved**, see `paper.pdf`: 21/62 = 0.3387
   becomes 0.2388, and the bound tau/(2(1+tau)) in part (i) is improved for
   every tau > sqrt(3) - 1. The closing remark of that subsection (lists such
   as 3, 7, 625) is superseded, since it uses each leader with the same
   fixed list of multipliers and keeps every integer as a potential leader.
6. **The true constant for squares is probably near the lower bound.**
   Linear programming for N <= 20 and K = 3N gives N*M within 1.0% to 1.4%
   of the prefix bound, with the ratio decreasing in N (Check 5). The
   article's open question "Does N M_{N,infinity} converge, and to what?"
   might have the answer sqrt(3) - 3/2. Neither the article's methods nor
   mine decide this.
7. **Scope of `dir:thm:published`.** Items (a) and (b) take their constants
   from the corrected third arXiv version of Lamzouri, Li and Soundararajan,
   as the proof says. Since these two constants are reused in the `prd` section,
   the dependence on the corrected version deserves a line in the statement,
   not only in the proof.

## 4. Suggestions

- Add a per-section verification column to the table of `Article/README.md`:
  how many results are covered by Lean, by a delivered certificate, or by an
  independent recomputation.
- Rename labels to match the section they live in, or add a generated
  label-to-file index next to the provenance tables.
- Give `zfg:lem:stable137` a quantitative form, or say explicitly that the
  dependence of the admissible perturbation on eta is not controlled.
- In `zfg:sec:squares`, record numerical values of N*M_{N,K} for small N next
  to the bounds. They are cheap to compute and show where the truth lies.
- The directory has no section on algorithms. A short one would be useful,
  with the same care about scope as `src:thm:dgrh`: which classical
  conditional algorithms need only Dirichlet L-functions and which need
  more. As far as I recall the literature (to be checked against the
  papers): Miller's primality test, Ankeny/Bach bounds for least
  non-residues and generators of (Z/n)*, deterministic square and r-th
  roots modulo a prime, Shoup's search for primitive roots, and Miller's
  equivalence of factoring with computing phi(n) use only characters modulo
  n. Adleman and Lenstra's construction of irreducible polynomials uses
  Kummer extensions of cyclotomic fields, and class-group algorithms use
  Hecke characters; these are outside the input theorem.

## 5. New ideas

- **Grouping by odd multiples** (in `paper.pdf`): leaders and followers,
  Hall matching, density rho_d, constant kappa_d.
- **A linear programme over blocks.** Every probability measure with a
  periodic zero set (for instance the equality cases of
  `fil:thm:meanbound`) is a possible block. Choosing leader densities per
  block type is a linear programme whose dual variables are prices of
  zeros. With two-atom and three-point blocks the discretised value is
  about 0.2352 for squares. Its exact value over all blocks, and whether it
  exceeds sqrt(3) - 3/2, are open.
- **Signed stability.** The numbers in comment 4 suggest a quantitative
  lemma: perturbations of the odd integers towards a progression of step
  below 2 cost linearly, others cost a fractional power. A proof would make
  the constructions effective.
- **A dual formulation of all lower bounds.** A function p >= 0 is a valid
  price if the zeros z of the transform of every probability measure satisfy
  sum p(z) <= length. The strip inequality behind `fil:thm:meanbound` gives
  the prices p_T(z) = 2 (T - z)_+ / T^2 and their mixtures. Are these all
  the extremal prices? If not, a new price would improve the lower bound
  for squares.
