# The three-player threshold for rational symmetric equilibrium

The full statement and proof are in `three_player_games.pdf`; the editable
source is `three_player_games.tex`.

The compiler transforms rational quadratic feasibility into existence of a
rational symmetric equilibrium in an anonymous three-player common-payoff
game. The mathematical construction is unconditional. Its undecidability
and Turing-degree consequences import the accepted H10(Q) theorem and degree
refinement from the supplied ProveIt `web` catalog.

Every rational equilibrium of a compiled game is fully mixed, arbitrarily
close to uniform, and has common payoff exactly `1/2`. An explicit real
equilibrium over `Q(sqrt(2))` always exists. The number of actions depends on
the input, and the paper makes no corresponding full-support claim about
all irrational equilibria.

## Compile a game

From this directory:

```sh
python3 code/compiler.py examples/linear_yes.json \
  --output examples/linear_yes_compiled.json \
  --tensor examples/linear_yes_tensor.json
```

The `--tensor` argument is optional. The compact compiled description
records the residuals, cubic gates, scale factors, action count, and explicit
real witness. With `--tensor`, every payoff is materialized. A payoff entry
is indexed by a sorted, zero-based action triple; the entry is the common
payoff for every player at every permutation of that triple.

Input coefficients and tolerances are exact integers or fraction strings.
Each input monomial is `[coefficient, exponent_vector]`. For example,
`Y - 1 = 0` is:

```json
{
  "nvars": 1,
  "quadratics": [[["1", [1]], ["-1", [0]]]],
  "epsilon": "1/4",
  "eta": "1/16"
}
```

At least one variable and one quadratic are required; constant, linear and
degree-two terms are supported. Rational coefficients can be converted to
the theorem's integer form by clearing denominators. The compiler does not
decide whether the input has a rational solution.

## Examples

- `linear_yes.json`: `Y=1`; 46 actions. The full 17,296-entry payoff tensor
  and an exact rational equilibrium are included. All 46 unilateral pure
  choices have payoff `1/2` at that equilibrium.
- `square_root_no.json`: `Y^2=2`; no rational symmetric equilibrium. The
  conclusion follows from the proven reduction, not numerical searching.
- `large_witness.json`: a large rational source witness, illustrating that
  the compact encoding does not need an a priori bound on solution height.

All three examples include their compiled descriptions. To recover a source
solution from any rational equilibrium, compute the pair differences,
divide the first `n+10` differences by the recorded radius, and then divide
the `h` coordinates by the compact coordinate `t`. The proof guarantees
`t>0` at every rational equilibrium.

## Verify

```sh
python3 code/verify.py
```

This uses only the standard library. It checks residual bounds,
homogenization and polarization against independently computed expressions,
the exact `Q(sqrt(2))` witness, the positive-example tensor and all pure
deviations, and the elementary two-action irrational-only example. Its
report is `verification/compiler_checks.json`.

With SymPy installed, also run:

```sh
python3 verification/check_gate.py
```

This verifies symbolic gate identities and parameter-uniform boundary
inequalities; its output is `verification/exact_certificates.json`.

The review notes distinguish mathematical arguments from finite checks.
Neither program is a proof assistant, and neither verifies the imported
H10(Q) premise. See the manuscript's final section for precise novelty
comparisons and limitations.
