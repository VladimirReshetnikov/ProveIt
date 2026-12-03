# Manuscript and implementation consistency audit

**Result: PASS.** No material mathematical or implementation inconsistency was found in the reviewed files. No source edits or additional optional test runs were needed.

## Scope

This review compared `three_player_games.tex`, `code/compiler.py`, `code/verify.py`, the three source example JSON files, and the recorded `verification/compiler_checks.json` against the independent derivation in the research proof memo. It was a mathematical and code inspection, not a proof-assistant verification or an external peer review. The previously recorded exact checks were read; they were not rerun merely to duplicate the existing verification.

## Mathematical claims

- The manuscript correctly states an unconditional polynomial-time reduction from rational quadratic feasibility. The accepted H10(Q) theorem is used only to infer undecidability and, with the stated degree refinement, Turing degree 0'. The manuscript does not infer many-one completeness for the halting problem from a Turing-degree assertion.
- The stated action count is correct: `d=n+10`, `m=s+2`, `k=d+3(m+1)=n+3s+19`, and `N=2k`. For `n=s=1`, `k=23`, `N=46`, and the full multiset table has `binomial(48,3)=17,296` entries.
- The compact quadratic encoding correctly excludes the rational homogenizing boundary by the equation `2t+2*zeta^2=1`. Its rational lifts are effective and have infinite fibers, without asserting a polynomial-time witness bound. The fixed real witness is correctly placed in Q(sqrt(2)).
- The cubic gate derivatives and elimination are correct: `c=a^2/2`, `b^2=a-a^3`, hence `(-a,b)` lies on `y^2=x^3-x`. The supplied square-area descent is complete and proves the needed rational-point classification without relying on a numerical rank computation.
- The derivative bound `||grad G||_infinity<=5`, the pair-mass multiplier proof, and all six gate-boundary sign estimates are valid. Their constants agree with the independent proof; `k>=5` suffices for the inequalities and the constructed family has `k>=23`.
- Gate interiority is proved at every real symmetric equilibrium. The use of rationality is correctly delayed until the elliptic-curve gate. The radial residual then makes the remaining input pairs interior, and the mass equations force every pair mass to be exactly `1/k`.
- The exact affine rational-locus formula and relative bound `max |N p_j-1|<=epsilon/4` follow as stated. The manuscript correctly allows additional irrational equilibria and does not claim rational equilibria maximize diagonal welfare.
- Cubic polarization gives exactly the first-order symmetric Nash condition, including saddles of the diagonal potential. Homogenization changes no feasible first derivative on the simplex. The payoff coefficient normalization correctly preserves equilibria and gives payoff `1/2` on the constructed rational locus.
- The two-player rational-polytope proof and the extension by `S^(r-3)` to every fixed player count `r>=3` are valid. The polynomial-size assertion is correctly restricted to fixed `r`. No fixed action count is claimed.
- The reverse reduction to rational quadratic feasibility is valid: nonnegative rationals are represented by four rational squares and multiplication gates reduce higher-degree products to quadratic equations. The denominator-bound corollary follows by finite exact enumeration.

## Compiler correspondence

- `compact_system` uses the intended coordinate order `(t,h,w,zeta,v)`. Its source residuals are the degree-two homogenizations, including linear and constant source terms.
- `Q_0` uses the manuscript's specific scale `1/[64*k*(d+1)]`, rather than the general coefficient-norm rule used for the other residuals. Its constant term is correctly `-radius^2` before scaling.
- The other residual scales use the coefficient norm after substitution `L_i(x/radius)`. All scales are positive exact rational numbers.
- The compiler's sparse polynomial for `G` agrees term by term with the cubic gate, including the coefficient `-1/2` of `a^2`, the coefficient `-1` of `c^2`, the signs of both cubic terms, and the coefficient `-1` of `b^2`.
- The homogeneous mass penalty is implemented in expanded form as `-M*S*sum(s_j^2)+(M/k)*S^3`. This equals the manuscript's `-M*S*sum((s_j-S/k)^2)` because `sum s_j=S`.
- Coefficient extraction divides by the correct orbit size `3!/prod(alpha_i!)`. Consequently every sorted multiset entry specifies all of its ordered pure profiles consistently. The coefficient-l1 bound and the payoff shift/scale match the manuscript.
- The explicit real-witness data stores the coefficient `radius/2` of `sqrt(2)` in the two intended difference coordinates, which equals `radius/sqrt(2)`.
- The compiler accepts rational source coefficients as a harmless extension of the integer-coefficient theorem. Such an input is equivalent to an integer-coefficient one after clearing denominators. The executable never attempts to decide source solvability.

## Examples and recorded verification

The delivered positive source is the **linear equation `Y-1=0`**, rather than the alternative quadratic example `Y^2-1=0` discussed during research. The manuscript's notation `Y=1` correctly describes this delivered instance. The compact point `t=h=w_1=v_1=1/2`, with all other coordinates zero, satisfies both versions, and therefore also the actual delivered linear instance.

The negative example is `Y^2-2=0`. Its lack of rational solutions is used mathematically, not inferred from a finite search. The large-witness example is `Y-1000000=0`; its compiler check verifies construction and the coefficient-independent real witness without claiming that the script finds a large rational equilibrium.

The recorded exact verification reports PASS, with:

- 12 residual coefficient-bound checks;
- 69 exact real-witness gradient coordinates across three instances;
- 78 independently evaluated polarization profiles;
- 12 independent homogenization comparisons;
- all 17,296 pure-profile interval checks for the positive game;
- all 46 exact pure-deviation payoff checks at its rational equilibrium;
- the two-action example with unique symmetric equilibrium `1/sqrt(2)`.

The independent polarization computation evaluates the original potential rather than merely repeating coefficient extraction. The exact pure-deviation computation sums over all opponent action pairs from the materialized tensor. These are appropriate consistency checks of the implementation. Their stated limitations correctly distinguish them from a proof of the general theorem or of the accepted arithmetic premise.

## Attribution and novelty

The manuscript credits the existing four-player package for compact rational encoding and distinguishes its stronger real-equilibrium and welfare guarantees. It also distinguishes the present anonymous common-payoff theorem from prior three-player results for general, symmetric, and zero-sum games. Worldwide priority is not claimed as established by the targeted literature search.

