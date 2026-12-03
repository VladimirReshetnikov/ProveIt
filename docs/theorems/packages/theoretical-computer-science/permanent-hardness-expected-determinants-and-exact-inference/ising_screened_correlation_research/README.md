# One exponentially screened Ising correlation retains permanent complexity

Research note, December 3, 2026. This package is a new proposed consequence of the ProveIt theorem collection, under the stipulated correctness of the source claims.

## Main result

On an explicit family of connected bridgeless cubic graphs with M vertices and logarithmic girth, fix a distinguished edge with positive weight tau. In the zero-field Ising model with independent positive edge variables bounded by eta < 1/3, the exact correlation of that edge's endpoints requires exp(Omega(log(M)^2 / loglog(M)^2)) rational arithmetic gates, assuming the November 24, 2026 permanent lower bound. The nonlocal correction is uniformly at most exp(-Omega(sqrt(M) log(M))), and all nonconstant Taylor terms below degree Omega(sqrt(M) log(M)) vanish at zero nonprobe weights. An explicit deterministic additive approximation uses a subpolynomial factor in the inverse error. See the proof in `paper.tex` / `paper.pdf`.

## Contents

- `paper.tex`, `paper.pdf`: full theorem, proofs, source dependencies, limitations and further research questions.
- `construction.py`: independent implementation of the local catalog's elementary high-girth cubic base construction; a streaming probe-ring constructor (the full host is quadratic in base size).
- `verify.py`: exact finite checks using Python's standard library and rational/integer arithmetic. Checks matching complementation, direct spin sums, edge deletion, positive-box telescoping, independent even/odd enumeration of the full small probe ring, and all six single-block specializations; also verifies three larger base graph instances.
- `verification.txt`: captured successful run. The larger ring sizes in the report are calculated from their base sizes, not fully enumerated.
- `sources.md`: pinned source locations and novelty/assumption audit.
- `Makefile`: build and verify commands.

## Reproduce

```
python3 verify.py
python3 construction.py 32 --base-json base32.json
make pdf
```

The graph constructor requires even n >= 32 for the asymptotic construction; its helper builds the smaller odd-path skeletons used in finite checks. To enumerate the larger probe ring without allocating the whole graph, import `iter_host_edges` and pass `base.edges` from `build_base(n)`. The PDF was compiled with pdfLaTeX and all pages rendered for visual inspection. No Lean formalization or independent proof of the imported permanent theorem is included.

The exact lower bound is for real rational arithmetic circuits, not arbitrary bit computation or stable numerical approximation. The topology is explicit and uniform, but the lower bound permits arbitrary real constants and nonuniform algorithms. Historical novelty has not been certified. The repository was read only; no files were committed or uploaded to it.
