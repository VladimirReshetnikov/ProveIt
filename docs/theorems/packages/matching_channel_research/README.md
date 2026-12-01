# Vanishing-information channels with exponentially large exact quantum message dimension

Research note, December 1, 2026.

**Start with `paper.pdf`** (9 pages). `paper.tex` is the complete editable source.

## Main mathematical results

For a graph with an even number N of vertices and a perfect matching, the input is a perfect matching M and the output is an odd vertex set U with probability proportional to the number of crossing matching edges minus 1 + rho, for 0 < rho <= 1. Write s for the minimum squared Euclidean norm of a point in the perfect matching polytope.

* Uniform capacity law: C = (1 - 2s/N)/N + O(N^-2) nats, with an absolute error constant. The leading law is proved directly, independently of the new repository claims.
* For complete graphs and the accepted logarithmic-girth cubic construction, capacity is respectively 1/N + O(N^-2) and 2/(3N) + O(N^-2). At a fixed 0 < rho < 1, exact one-way unassisted quantum simulation needs respectively Omega(N) and Omega(sqrt(N)) qubits, by the accepted positive-shift PSD rank lower bound.
* Uniform admixture t* = 4(1-rho)/N admits an exact O(log N)-bit classical protocol at and above the threshold. Every fixed fractional distance below t* retains the quantum lower bound. The TV distance at t* is asymptotic to 4(1-rho)/(sqrt(pi)*N^(3/2)).
* Unlimited shared randomness permits an exact prefix-free protocol of expected length 2+O(1/N) bits (unbounded worst-case length). Without any message, the best worst-case TV error on either hard graph family is Theta(1/sqrt(N)). A finite-seed/entanglement/message dimension tradeoff is also proved.

The lower bounds are for fixed-size one-way messages without shared resources, not for arbitrary approximate simulation, general time complexity, or unrestricted public-coin protocols. The near-threshold lower bound concerns the specified uniform admixture and fixed fractional distances from the threshold; it does not cover every sequence approaching t* from below. The capacity calculation concerns all perfect matchings of each host graph.

## Reproduce

```
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Python uses only the standard library. The verification checks exact rational moments for every perfect matching and odd cut of K10 and the hexagonal prism (524,800 pairs), several input mixtures, and noise/decoder identities for representative columns. It additionally evaluates a finite binomial TV sum exactly and computes illustrative floating-point mutual information values up to N=320. The computations do not establish the asymptotic proofs or the imported PSD lower bound. `verification.json` and `verification.txt` contain actual run results.

The source uses a standard TeX Live installation with AMS packages, Latin Modern, geometry, microtype, booktabs, xcolor, enumitem, hyperref and mathtools. The PDF was built successfully and all nine rendered pages were reviewed for layout; no overfull boxes or unresolved references remained.

## Dependency and novelty status

`provenance.md` identifies the exact inspected repository files, theorem statements and literature-search scope. The two imported results are accepted as requested, not independently verified. No Lean formalization of the new arguments was performed. The work provides explicit written proofs and a candidate research contribution; independent mathematical review and worldwide novelty/priority remain unestablished. No repository files were modified.
