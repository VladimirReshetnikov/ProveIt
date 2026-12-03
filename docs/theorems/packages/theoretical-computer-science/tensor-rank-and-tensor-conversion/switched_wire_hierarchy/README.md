# A sharp hierarchy of multipartite tensor conversion tests

Research note, 1 December 2026. The new deductions assume the Euclidean-price theorem in the cited November 24 OpenAI manuscript, as requested. All positive conversion results are constructive and do not require that theorem.

## Main results

Let N=2h, q>=2, G be a connected simple graph on N parties, and M a perfect matching. The source U is the all-party direct sum of dimension-q^h wires, one per edge of G. The target T is the product of dimension-q wires on the h matching edges. The extremal coarsening cost is the largest asymptotic number of source copies per target copy after any grouping into at most r superparties, maximized over G and M.

* For s=r-1 and fixed N, the limit as q grows is exactly B_s/h, where B_s=sh-floor(s^2/4). A path with its reflection matching attains the entire curve.
* For every 2<=r<N, with one sufficiently large q, U^(B_(r-1)) and T^h pass all at-most-r coarsenings by exact local maps, but fail a specific (r+1)-grouping even asymptotically one-for-one, with exactly returned catalysts and subexponential common-diagonal assistance.
* For fixed q and growing even N, the extremal coarsening cost is uniformly asymptotic to [1/(r-1)+log2(N-1)/(h log2 q)]^(-1). Again the path attains the curve. For binary demand the full cost is asymptotic to N/(2 log2 N).
* The key upper bound simultaneously extracts a multinomial-sized common diagonal from a direct sum of equal-type branch products and routes the wire resources. A weighted-tree central-cut majorization proves the large-alphabet bound.

These claims are about the specified switched-wire class, not arbitrary tensor pairs. Concentrated source capacity distinguishes this construction from prior matching-switch constructions. The manuscript discusses this limitation, the very large source local dimensions, exact rather than approximate restrictions, and unverified publication priority. The new proofs are human-readable; no new Lean formalization is claimed.

## Files

- `paper.tex`: complete self-contained manuscript, apart from the stated external theorem.
- `paper.pdf`: compiled manuscript.
- `verify.py`: standard-library-only finite checks for the weighted-tree inequality, path cut counts, routing capacity, strict hierarchy arithmetic and multinomial multiplicities; numerical examples of the proven bounds.
- `verification.txt`: actual output of `python3 verify.py`.
- `sources.md`: inspected source links and provenance.
- `SHA256SUMS`: SHA-256 checksums of the six preceding files.

Rebuild: `pdflatex -halt-on-error -interaction=nonstopmode paper.tex` twice. The build was run successfully twice and the PDF pages were rendered and inspected. Run `python3 verify.py` to repeat the finite checks. No GitHub files were modified. The checks are not a proof of the imported spectral theorem or an independent machine verification of the entire note.
