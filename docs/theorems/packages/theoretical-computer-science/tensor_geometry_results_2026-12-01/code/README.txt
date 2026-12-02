CODE: REPRODUCTION AND CERTIFICATE CHECKING

Run the commands below from the archive root, not from inside code/.
Python 3.11 or later is recommended. Install the versions used for the
numerical artifacts with:

  python3 -m pip install -r requirements.txt

Only NumPy, SymPy, and Matplotlib are needed. The scripts do not download
data, access network services, use an SDP solver, or alter the manuscripts.
Generated reports and figures are written beneath the archive root.

1. COARSENING-HIERARCHY CONSTRUCTION

  python3 code/verify_hierarchy.py
  python3 code/verify_hierarchy.py --output verification/hierarchy.json

Dependencies: Python standard library only.

Checks the finite grid construction, exact integer minimum-cost assignment,
full intergroup matching multiplicities including internal pairs, perfect
matching properties, reversal permutations, wire congestion, and the stated
parameter inequalities. The Hungarian assignment is checked against integer
dual potentials. The saved run includes 7,309 group colorings, 10 routing
cases, and 48 assignment-optimality checks.

Output: verification/hierarchy.json.
The fixed seed is recorded in the report. The selected finite grids and
parameters do not exhaust the theorem's infinite parameter range.

2. CIRCULANT CAPACITIES AND THE GEOMETRY FIGURE

  python3 code/verify_cycles.py
  python3 code/verify_cycles.py --root /absolute/path/to/another/output-folder

Dependencies: NumPy, SymPy, Matplotlib.

For n = 3,...,40, checks the regular-polygon primal objective against the
closed form and verifies the Fourier-Laplacian dual certificate. Includes
all-pairs demands and five deterministic random nonnegative circulant
demands per n, totaling 228 instances and 10,469 Fourier multiplier
comparisons. NumPy checks are numerical with stated tolerances.

The square-diameter certificate C = 2 sqrt(2) is also checked using exact
SymPy algebra, including its rank-one positive semidefinite dual slack.

Outputs:
  verification/cycles.json
  figures/cycle_geometry.pdf
  figures/cycle_geometry.png

The figure displays a seven-party source and all-pairs target, with a
comparison of the proved rate formulas. The displayed rate curves are
q->infinity limits at each fixed n; they are not finite-q equalities.

3. FIXED-ALPHABET TARGET AND ALL BIPARTITE GROUPINGS

  python3 code/verify_binary_target_gap.py
  python3 code/verify_binary_target_gap.py --output verification/binary_target_gap.json

Dependencies: Python standard library only.

For n = 3,...,14 and q in {2,3,5}, checks every nontrivial bipartite cut:
98,208 exact integer matrix-rank comparisons. Confirms that each grouping
admits an exact one-copy matrix restriction, and checks the closed formula
for the best flattening ratio. Also evaluates the proved rate/cost intervals
for binary targets at several larger n.

Output: verification/binary_target_gap.json.

Here b = floor(n^2/4). Target wires have dimension q; a source branch has
dimension q^b. The matrix-rank comparisons are exact, whereas displayed
logarithms and interval values use floating-point arithmetic.

4. EXACT RATIONAL PRIMAL-DUAL CERTIFICATE CHECKER

  python3 code/check_cycle_certificate.py verification/square_certificate.json
  python3 code/check_cycle_certificate.py verification/square_certificate.json --output verification/square_certificate_checked.json

Dependency: SymPy.

This program CHECKS a supplied certificate; it does not solve or optimize
the general SDP. A certificate is a JSON object with the following fields:

  source_exponents : n positive rational values b_i in cycle order.
  points           : n coordinate vectors of the same dimension.
  demands          : distinct triples [i,j,a] with 0 <= i < j < n, a > 0.
  edge_dual        : n nonnegative cycle-edge dual weights.
  demand_dual      : one positive dual weight per listed demand, in order.

Use JSON integers or rational strings such as "7/12" for all numbers.
Point coordinates and dual entries must be rational; square roots belong
only in the resulting symbolic primal objective.

The checker verifies squared side constraints, exact positive
semidefiniteness of the dual Laplacian difference by rational Schur
complements, and an exact rational upper bound. It computes the primal value
symbolically. Only the optional decimal display uses floating point.

The supplied square certificate has a symbolic lower bound 2 sqrt(2) and a
rational upper bound differing by about 2.02e-42. This is distinct from the
exact algebraic equality certificate in verify_cycles.py.

Output: printed JSON, and the requested file if --output is supplied.

DEPENDENCY VERSIONS USED

  NumPy       2.3.5
  SymPy       1.14.0
  Matplotlib  3.10.8

These are pinned in requirements.txt. The first and third scripts need none
of these packages. Standard Python virtual environments can be used if
desired.

INTERPRETING A SUCCESSFUL RUN

PASS validates the stated finite checks. It is not a formal proof of the
general theorems and does not independently validate the accepted
Euclidean-price/spectral-curvature inputs. Human-readable analytic proofs
are in the two manuscripts, and the source manifest records the references.

No Lean or Rocq formalization of the contributed theorems is included.

