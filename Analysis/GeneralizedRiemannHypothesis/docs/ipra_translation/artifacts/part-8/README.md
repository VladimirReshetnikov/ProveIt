# Replay artifacts, part 8

Proof objects, checks and provenance cited in the report ([`../../report.pdf`](../../report.pdf)) as `artifacts/part-8/...`. They were produced against ProveIt revision [`36001bdd36a7`](https://github.com/VladimirReshetnikov/ProveIt/tree/36001bdd36a7aa5049c0b7f52f94b26bd45cdd8c); pinned links in the report for this material use the same revision. Paths in this directory are relative to it, so run the replays from here. `../../verify.py --artifacts` runs this bundle together with the others.

The report's text is the merged document in `../../chapters/`; the separate report that originally accompanied these files has been folded into it.

## Reading the results

| Location | Result and verification |
| --- | --- |
| `cert/` | Canonical monic quotient and remainder, coefficient identities, and equivalence of the literal divisor mask to zero remainder. Object proofs in Lean and independent small-case exhaustive tests. |
| `analytic/` | Quadratic-character interval bound and theta shell moment. Explicit strip near real part one for every character. Fifteen rational complex-disk certificates, their verifier, a verified family of finite Cauchy object proofs and three numerical-prime Gram object identities. |
| `spectral/` | Lower-tail certificate, search over generator words, deterministic selection of original short columns and quantitative pivot bounds. Proof covers both explicit target matrices and implicit orbit correlations. Exact finite examples. |
| `flags/` | Flag grades for rectangular integral gauges and Hermitian norms, a lower bound in every finite algebraic extension, and a rank-interval recursion for the labelled short determinant. General argument on paper, three checked binary object rules and an exact rational implementation. |
| `comparison/` | Signed upper and lower determinant rows, their sharp rounding reserve, and the improved retained-cost comparison. Object derivations in Lean and rational regression checks. |
| `provenance/` | Source blob identifiers, individual acceptance conditions for all 21 obligations, and aggregate replay records. |

The [translation report at that revision](https://github.com/VladimirReshetnikov/ProveIt/tree/36001bdd36a7aa5049c0b7f52f94b26bd45cdd8c/Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation) contains the earlier conclusions used here. The files of part 7 (now in [`../part-7/`](../part-7/), then under `addendum/part-7`) supply the previous polynomial interfaces and the simultaneous lower-margin verifier.

## Replay

Use a Python 3 environment (tested with Python 3.12 and SymPy 1.14) with assertions enabled. From this directory:

```sh
python3 -B verify.py
```

For the Lean modules, use a checkout of the pinned ProveIt revision with the root project's Lean 4.32.0 toolchain and the package revisions in its Lake manifest. The analytic subproject has a separate toolchain. Set the absolute checkout path below and run:

```sh
repo=/absolute/path/to/ProveIt
python3 provenance/check_sources.py "$repo"
python3 -B verify.py --only-lean --repo "$repo"
```

To select an explicit Lake executable add `--lake /absolute/path/to/lake` and make the corresponding Lean executable available in the environment. The monic-division replay uses the compatibility transformation from the upstream part-5 artifact and builds its supplemental imports from source in a fresh temporary directory. The other new Lean files import the ordinary root object libraries. Each uses `#print axioms` for the named results. The audited host dependencies are `propext`, `Classical.choice` and `Quot.sound` or a subset. There are 39 audited declarations in five new Lean modules, including 21 in the monic division file. The proof terms produced have the object axiom family `PRAAx`. The final judgment for GRH is absent.
