# Hard perfect matching on logarithmic-girth cubic graphs

Research note, December 1, 2026.

## Main result

For every even n >= 32, the deterministic construction produces a connected, bridgeless, simple cubic graph on N = n(2n-3) vertices with girth >= floor(log2(n))-2. A face of its perfect-matching polytope is linearly isomorphic to the complete-graph matching polytope, preserving every odd-cut slack entry. The edge-weight polynomial projects to the permanent of order n/2 using only 0, 1, and variables.

With the recent source theorems accepted as requested, the graph family has exponential-in-sqrt(N) SDP order lower bounds even for constant-factor approximation of nonnegative costs, a sharp additive odd-cut violation threshold at one, superpolynomial border arithmetic circuit lower bounds, an FPRAS for arbitrary nonnegative rational weights and an approximate weighted sampler. A deterministic subexponential exact algorithm for zero-one weights follows from the sparse counting-SAT input.

## Files and reproducibility

- `paper.tex`, `paper.pdf`: complete mathematical argument and compiled manuscript.
- `construction.py`: standard-library Python deterministic graph construction, girth verification, perfect-matching enumeration, slack equality checks, and binary-weight gadget verification. The finite checks are not formal verification of the asymptotic theorem.
- `verification.txt`: actual test output. The test deliberately exceeds the conservative asymptotic girth guarantee on several small inputs to exercise the switch logic.
- `example_n8.json`, `example_n32.json`: actual generated graphs with 104 and 1,952 vertices and certified girth at least 5 and 10. `edges` is the full edge list; `extra_edges` are the cubic-completion edges; `path_edges` are the internal path edges. Each row of `external_edges` is `[i,j,p_ij,p_ji]`, giving the host edge representing the original edge i-j. Vertex and path labels are zero-based.
- `sources.md`: provenance and dependency audit.
- `Makefile`: build and test commands.
- `SHA256SUMS.txt`: checksums of the delivered artifacts (excluding itself).

Requires Python 3.10+ (standard library only), and a TeX Live installation with pdflatex, AMS packages, Latin Modern, geometry, microtype, enumitem, booktabs, TikZ and hyperref to rebuild the PDF.

```sh
make
make check
python construction.py --n 32 --girth 10 --output example_n32.json
python construction.py --n 128
sha256sum -c SHA256SUMS.txt
```

The default target is max(3, floor(log2(n))-2). The theorem guarantees success for even n >= 32; the implementation also supports small illustrative instances. A higher custom target is experimental and may fail. The explicit polynomial-time construction is not claimed to be optimized for large n. The code does not implement the imported FPRAS or counting-SAT algorithm.

## Status

The structural transfer and binary-weight gadget are proved in the manuscript without the new external complexity inputs. The complexity consequences assume the source results. The strongest PSD and arithmetic exponents are paper-level claims with narrower formal coverage in the cited repository. The weaker arithmetic exponent uses Anthropic's reported Laurent-series border theorem. No Lean build or independent verification of the imported theorems was performed. A targeted comparison with related ProveIt reports and public literature was conducted, but not an exhaustive novelty search. No named open conjecture is claimed solved here, and no changes were made to any repository.
