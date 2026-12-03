# Derandomization in Small Characteristic and Ordered Nonabelian Constraints

**Research note — December 2, 2026**

This is a proposed research extension of the results catalogued in
[VladimirReshetnikov/ProveIt/docs/theorems](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems), including its `web` subtree. The two imported Hamiltonian-cycle circuit lower bounds are accepted as requested, not independently certified.

## Results

1. A black-box hitting-set construction for unrestricted-depth arithmetic circuits with promised output individual degree less than the characteristic, including all multiaffine outputs over F_2. It also covers ordinary Laurent-series border size. Under the strong imported lower bound, the size and generation time are `exp(exp(O(sqrt(log N) log log N)))`; the weaker bound gives `exp(exp(O((log N)^(3/4))))`. N bounds the variables, total output degree and circuit size. Points are evaluated in a finite extension of the input field; the enumeration streams in polynomial space.
2. All-characteristic Pfaffian network compilation and deterministic coefficient support testing, including commutative monoid constraints over finite fields.
3. Deterministic `2^(L^o(1))` time and polynomial space for exact ordered group-labeled matching on arbitrary graphs, and more general Pfaffian networks, for each fixed finite group with a normal Sylow p-subgroup and abelian quotient, over a fixed finite field of characteristic p. Repeated reads of assignment bits are allowed. The theorem yields decision, witness recovery, and enumeration with worst-case delay, not counting.
4. A degree-sensitive filter for nonlinear modular equations and ordered p-group programs. For UT_a(F_p), the target indicator has degree at most `(p-1)*a*(a^2-1)/6`, giving growing-group regimes without building the group table.

## Files

- `paper.tex`: self-contained LaTeX proof, statements, assumptions, algorithms, limitations, bibliography.
- `paper.pdf`: compiled 13-page manuscript.
- `checks.py`: executable, standard-library-only finite exact tests of the proof mechanisms.
- `checks.txt`: recorded output from running the tests.
- `SOURCES.md`: repository paths, blob identifiers, and dependency/novelty ledger.
- `build.sh`: compile the paper and run the tests.
- `SHA256SUMS`: checksums for the delivered files (excluding the checksum file itself).

## Reproduce

Use Python 3.10 or newer and a TeX Live installation with the standard LaTeX, AMS, Latin Modern, geometry, microtype, xcolor, and hyperref packages.

```sh
python3 checks.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Or run `bash build.sh`. The compilation may produce auxiliary files. Check the originally delivered files before rebuilding with `sha256sum -c SHA256SUMS`.

The finite checks use exact arithmetic modulo small primes. They do not verify the imported circuit hardness, prove universal hitting-set coverage, or constitute a Lean formalization. The proof gives an asymptotic deterministic algorithm with constants depending on the fixed characteristic and the imported lower bounds; those constants are not numerically specified. The archive contains research-grade proof text and small mechanism tests, not a tuned implementation of the asymptotic hitting-set generator.

## Scope

This manuscript does not establish general positive-characteristic PIT for arbitrary output degree, a polynomial-time algorithm for ordered matching, or a counting algorithm. The comparison with existing work is targeted rather than a complete priority search. In particular, see Goel's December 1 expanded preprint on bounded-treewidth ordered group-labeled perfect matching; the present result is a conditional decision extension to arbitrary graphs. The new work has not been peer-reviewed or machine-verified.
