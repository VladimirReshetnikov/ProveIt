# Universal expander amplification of Sidorenko counterexamples

Research note dated 3 December 2026. Conditional on the claimed results in ProveIt web families 161 (Sidorenko counterexample) and 178 (deterministic Ramanujan graphs). The central transfer only uses family 161 and the published symmetric regular-host reduction of Coregliano–Razborov (arXiv:2108.06599, Theorem 8.2). Family 178 is used for the deterministic induced-universality corollary.

## Contents
- `paper.tex` — full eight-page manuscript with proofs, explicit bounds, diagram, source references, and further research questions.
- `paper.pdf` — compiled manuscript.
- `verify.py` — standard-library Python: finite source-pattern checks, generic augmentation, exact rational terminal-contraction checks on a toy model, block-kernel identities, and an optional exact proposed-host verifier.
- `verification.txt` — output of the executed tests.
- `SHA256SUMS` — hashes of the preceding files and this README.

## Reproduce
```
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 verify.py
sha256sum -c SHA256SUMS
```
Check hashes before rebuilding PDF if the TeX engine embeds fresh timestamps.

Optional: `python3 verify.py --host host.json` with `{"n": q, "edges": [[0,1], ...]}` checks a proposed finite connected nonbipartite regular negative host and calculates the exact rational parameters and integers L,R. Counting the homomorphisms of the 35-vertex graph can be impractical; no actual negative host is supplied or claimed to have been computed. The proof of existence is independent of these computations.

Optional: `python3 verify.py --augment skeleton.json` with `{"n": N, "edges": [[0,1], ...], "L": 2, "R": 1}` generates the corresponding augmented graph. The example L,R are only structural parameters, not certified negative-gadget parameters. For the theorem's density guarantee use L,R from a certified negative host.

## Verification and limitations
The script was executed successfully; it checks the finite combinatorial structure and exact identities, not the imported Sidorenko theorem or the universal proof. The manuscript has been compiled and visually inspected. The construction is a conditional mathematical deduction, not a new Lean formalization or a claim of confirmed literature priority. The large regular witness is existential; its exhaustive discovery is not bounded quantitatively. The generated patterns need not be regular or high-girth. The theorem index and web catalog were consulted selectively rather than exhaustively.
