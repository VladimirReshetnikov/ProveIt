# Two constructive extensions of the ProveIt theorem collection

Research notes prepared for Vladimir Reshetnikov with AI assistance.  
Date: December 1, 2026.  
Inspected ProveIt snapshot: `2df1f4df10406ce14a833d94e6b42984e5020495`.

This archive contains two complete mathematical manuscripts, their LaTeX
sources and compiled PDFs, executable exact-arithmetic constructions and
checks, independent mathematical review notes, and a pinned source ledger.
The recent foundational theorems in the supplied collection are accepted as
premises, as requested. Each manuscript separates those premises from its new
constructions and deductions.

## 1. The three-player threshold for rational symmetric equilibrium

**Read:** `three_player_games/three_player_games.pdf` (11 pages).

For any nonempty list of `s` integer quadratic equations in `n` variables,
and any rational tolerances `0 < epsilon <= 1` and `0 < eta <= 1/4`, there
is a polynomial-time construction of an anonymous common-payoff game with
exactly three players and

    N = 2(n + 3s + 19)

actions per player. It has a rational symmetric Nash equilibrium if and only
if the original quadratic equations have a common rational zero. Every
rational symmetric equilibrium is fully mixed, satisfies

    max_j |N p_j - 1| <= epsilon/4,

and has common expected payoff exactly `1/2`. Every pure-profile payoff
lies in `[1/2-eta, 1/2+eta]`. An explicit real equilibrium over `Q(sqrt(2))`
is supplied independently of the equation coefficients. The rational
equilibrium set is described exactly by a compact quadratic encoding, with
explicit decoding to the original rational solutions.

The essential new mechanism is a **cubic rational arithmetic gate** whose
stationary equations give `b^2 = a - a^3`. Fermat's square-area obstruction
forces its small rational stationary point to have `a=b=c=0`, thereby
enforcing an arbitrary quadratic residual. A penalty on paired action
masses prevents rational boundary equilibria from bypassing the gates.
Cubic polarization then supplies three-player identical payoffs.

Accepting the catalog's claimed negative solution to Hilbert's tenth problem
over `Q`, rational symmetric equilibrium existence in this class is
undecidable. Accepting its degree refinement, the problem has Turing degree
`0'`. Every rational symmetric two-player game has a rational symmetric
equilibrium, so this establishes the exact **two-versus-three-player
threshold** for anonymous common-payoff games. The construction extends to
every fixed number of players at least three. There is no total computable
bound on the denominators needed by positive instances of the constructed
family.

### Scope of this advance

The inspected `rational_team_games` source gives a four-player construction
and explicitly leaves the three-player threshold open. The present result
settles the threshold for the rational decision problem. It does **not**
preserve the stronger source guarantee that every *real*, including
irrational, symmetric equilibrium is interior. Nor does it assert that all
rational equilibria maximize diagonal welfare. The number of actions is
part of the input. General three-player equilibrium universality and general
three-player rational-equilibrium reductions already appear in the earlier
literature; common payoffs, the cubic arithmetic gate, and the exact rational
locus with boundary control are the contribution here.

The delivered compiler implements the construction using exact fractions.
The positive example has 46 actions and includes all 17,296 unordered
pure-profile payoff entries and a verified rational equilibrium. The
negative example encodes `Y^2 = 2`; its lack of a rational equilibrium follows
from the theorem and irrationality of `sqrt(2)`, not a finite search.

## 2. Gaussian moments with hard normalization

**Read:** `isotropic_normalization/gaussian_moment_hierarchy.pdf` (12 pages).

For every `n,L >= 1`, rational `0 < eta <= 1/2`, and real matrix
`A in [-1,1]^(n x n)`, the second paper constructs an explicit real-analytic
potential `U_A` on `R^(2Ln)` with known unique minimizer zero, `U_A(0)=0`,
and Hessian bounded everywhere between `(1-eta) I` and `(1+eta) I`.

Its probability law agrees **exactly** with the standard Gaussian on every
joint polynomial of total degree less than `4L`. Thus it is exactly centered
and isotropic. Nevertheless its Gaussian-relative normalizer and each
designated next coordinate moment satisfy

    Z_A = 1 + lambda * perm(A),

    E[X_1^(4L)] / (4L-1)!! = 1 - rho_L + rho_L / Z_A,

    rho_L = 2^(4L) / binom(4L,2L)^2,

with explicit positive rational `lambda`. The description length and
precision needed to recover a 0-1 permanent are polynomial in `n,L` and
the parameter bit lengths. Both scalar answers are rational when `A` is
rational.

The proof combines a positive Gauss-Legendre quadrature feature with a
parity argument on blocks of `2L` coordinates. Nonpermutation terms have
at least two odd blocks. A test polynomial needs total degree at least `4L`
to cancel both blocks. The exact first quadrature error supplies the
displayed next-moment identity.

### Elementary specialization

The case `L=1` requires only rational parameters, exponentials and a logarithm.
Write `q(t)=t exp(-t^2/2)`, `z_j=q(x_j)q(y_j)`, and

    H_A(x,y) = product_i [(1/n) sum_j a_ij z_j] * product_j z_j,
    delta = eta/(128 n^2),
    U_A(x,y) = ||(x,y)||^2/2 - log(1 + delta H_A(x,y)).

All joint moments through degree three are Gaussian, and

    Z_A = 1 + [delta/(27n)^n] perm(A),
    E[X_1^4]/3 = 5/9 + 4/(9 Z_A).

This achieves the simultaneous hard normalizer and exact whole-law isotropy
proposed as a further extension in the inspected
`gaussian_inference_research` package. The general hierarchy retains the hard
normalizer while matching all lower joint moments.

Classical #P-hardness of the 0-1 permanent gives exact and specified
fine-precision hardness without the recent claimed lower bound. Accepting
the `web` catalog's AF-V01/AF-V05 gives a lower bound of
`n^(Omega((log n)^(1/3)))` for exact arithmetic/rational circuits. The border
conclusion for the polynomial normalizer additionally uses AF-V02. These
claims concern the parameter-to-answer map, not algorithms furnished with an
integration oracle or unrestricted transcendental primitives. They do not
claim constant-accuracy sampling hardness: a known Gaussian approximates
the constructed law in total variation.

An accompanying rigidity proof explains the sharp endpoint: under the
stated integration-by-parts conditions, a centered isotropic positive
density must be Gaussian if its potential Hessian is everywhere above the
identity or everywhere below it. Therefore a non-Gaussian isotropic example
must have an eigenvalue below one somewhere and an eigenvalue above one
somewhere. These need not occur at the same point or involve an entire
Hessian matrix on one side of the identity.

## Proof status, novelty, and source use

The manuscripts contain complete mathematical arguments for the new
constructions and reductions. Independent AI-assisted reviews checked the
proofs and implementation consistency; their reports are included. This
archive is not a Lean/Rocq formalization and has not undergone external
peer review. The finite computations support the constructions and catch
algebraic or implementation errors; they do not replace the proofs.

The main catalog, its statement index, the `web` hierarchy and selected
relevant manuscripts were inspected. The source ledger pins exact paths and
Git blobs. Targeted primary-literature comparisons are discussed in both
papers. The claims of new contribution are relative to the inspected
collection and that comparison; worldwide historical priority is not
certified. In particular, neither general Nash universality, Gaussian
integral representations of permanents, nor finite Gaussian moment matching
alone is claimed as new.

## Contents

- `three_player_games/`: first manuscript, exact compiler, three source
  examples, compiled descriptions, the full positive-example payoff tensor,
  rational equilibrium, symbolic certificates, and two review notes.
- `isotropic_normalization/`: second manuscript, standard-library exact
  verification, results, pinned source manifest, and independent review.
- `metadata/source_ledger.json`: source roles, commit and blob identifiers,
  accepted premises, and nearby primary literature.
- `metadata/verification_summary.json`: recorded checks and PDF inspection.
- `Makefile`: aggregate build and verification targets.
- `requirements-optional.txt`: optional dependency for the symbolic gate
  certificates. The compiler and both core verification programs use only
  Python's standard library.
- `SHA256SUMS`: checksums of the delivered files, excluding this checksum
  file itself.

## Reproduction

Python 3.10 or newer is recommended. From the extracted archive root:

```sh
make verify
```

This reruns both standard-library verification programs and refreshes the
recorded results. For the additional symbolic certificates:

```sh
python3 -m pip install -r requirements-optional.txt
make verify-symbolic
```

To rebuild the PDFs, install a normal TeX Live or MiKTeX distribution with
`latexmk`, pdfLaTeX, Latin Modern, AMS packages, `geometry`, `microtype`,
`booktabs`, `enumitem`, `xurl`, `hyperref`, and `fancyhdr`, then run:

```sh
make all
```

The compiled PDFs are already included. No network access is required for
the verification programs. To check archive contents against their delivered
hashes before rebuilding or refreshing reports:

```sh
sha256sum -c SHA256SUMS
```
