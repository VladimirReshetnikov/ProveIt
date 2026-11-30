# Quadratic smoothing at one

The file QuadraticSmoothing.lean imports the ProveIt root object calculus. Its two closed statements have type `Prf PRAAx []` for the displayed smoothing inequalities. three_term_amgm is an object rule on arbitrary terms and contexts. The compilation used the root Lean 4.32.0 environment with the repository-pinned Mathlib. The kernel audit in kernel-audit.txt lists the host axiom dependencies of the proof constructors.

From a ProveIt checkout run

```sh
lake build IPRADerivations.Core.CommonLemmas:olean IPRADerivations.Core.BoundedSums:olean
lake env lean /absolute/path/to/QuadraticSmoothing.lean
lake env lean /absolute/path/to/SignedAbel.lean
```

Run `python3 check_smoothing.py` for the finite rational replay. Supply `--max-modulus 32` to include more tables. The script validates each enumerated character against the entire multiplication table and checks each smoothed weight, convolution identity, rational error, and bounded sample tails. The mathematical theorem ranges over every modulus and every larger cutoff.

SignedAbel.lean constructs uniformly quantified signed Abel estimates for arbitrary PR rows with parameters. Its hypotheses must be derived for the concrete tables and weights.

The two direct imports matched their Git blob IDs at the report revision 40245fbaea8b8d2a9c4dc1519ce6cbfabdc1a5b1: CommonLemmas.lean — 82bcdb059a2a2bbef20287796c55a18e3fab06d4, BoundedSums.lean — fd2bd36b6a42891a957639cdf9bd593fae010101. The cited existing Sums.lean has blob 84a9d7ae7f9e31cbda71a6b07a9d318bf0f3e16a. The available build checkout was ccf0d9a5882726d5aa249585711ced3ee9b2c26b.

check_involution.py verifies the weighted character fibers in the prime-selection proof for all units and all classes of order dividing two through modulus 40. It also implements the finite prime horizon as an exponent pair that avoids expanding very large powers of two.
