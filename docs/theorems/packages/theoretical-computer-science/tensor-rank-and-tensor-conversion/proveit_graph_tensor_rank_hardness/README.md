# Hardness of approximating an asymptotic tensor rank exponent

Research note, December 2, 2026. This is a conditional derivation from the catalogued upstream theorems, not an independently verified proof of those theorems.

For a simple graph G with m edges, let H be the graph obtained by adding one private vertex and two edges to complete a triangle on each original edge. Let C = Max3Cut(G), and Gamma = log2(asymptotic rank of the binary graph tensor of H), over any fixed field. The paper proves

    (m-C)/1600 <= 9m/4 - Gamma <= 3(m-C)/4.

It also proves MaxCut(H) = 2m. With a gap-preserving reduction from the perfect-completeness Max-3-Cut problem, distinguishing Gamma/m = 9/4 from Gamma/m <= 9/4 - 1/192000 is NP-hard. With maximum graph degree 34 the gap is 1/25760000. All edge dimensions remain 2. The corresponding normalized absolute approximation tolerances are 1/500000 and 1/60000000. An explicit polynomial-size geometric relaxation has the same gap-hardness.

## Contents

- `paper.tex` and `paper.pdf`: complete 9-page research note, including the new proofs, input model, source links, and limitations.
- `verify.py`: standard-library-only Python checks of rational inequalities, finite gadgets, example graph identities, and degree-reduction rounding. Also generates reductions as JSON.
- `verification.txt`: recorded execution of the verification suite.
- `examples/`: two inputs and their generated triangle expansions, with exact cut counts and the conditional rank-exponent bounds (not computed tensor ranks).
- `SOURCES.md`: source inventory and precise dependency scope.
- `SHA256SUMS`: integrity hashes of the deliverable files other than itself.

## Reproduce

Run from this directory:

```sh
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS   # before rebuilding PDF; recompilation changes metadata
```

Generate an example reduction:

```sh
python3 verify.py --input examples/k4.json --mode direct --output output.json
```

The input is a JSON object with `n` vertices numbered 0,...,n-1 and an `edges` array of pairs. Mode `direct` takes a simple graph. Modes `simple` and `bounded` allow repeated edge occurrences and loops; they implement Lemmas 5.1 and 6.1 before triangle expansion. The output includes the base graph, the expanded graph, the designated triangle partition, the known maximum cut and maximum degree. For base graphs of at most ten vertices, the script also exhaustively computes the base Max-3-Cut and reports the proven conditional bounds. The CLI is a generator of the graph part of the reduction, not a solver for Max-3-Cut on large graphs, nor an implementation of the upstream PCP reduction.

## Scope

The imported matrix-multiplication and spectral-geometry results are treated as hypotheses per the research request. A third recent result, the all-field complete-graph tensor upper bound of Zhou, is explicitly imported from outside the supplied catalog. The paper is a mathematical proof of the resulting implication and does not certify these premises, establish publication priority, give a Lean proof, or claim a runtime lower bound beyond NP-hardness. The finite checks are supplementary, not a replacement for the general proof. No repository files have been modified.
