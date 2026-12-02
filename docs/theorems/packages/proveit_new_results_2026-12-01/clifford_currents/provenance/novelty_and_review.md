# Novelty comparison and proof review

## What was inherited

The pinned predecessor is ProveIt's `nonabelian_spin_current.tex`, at commit
`54e62a54e3b73b6327180eac349e94d11398c9e8`. It defines the matrix current and
its Sylvester-inverse quadratic penalty, proves exact current elimination on
the line, and explicitly notes that periodic holonomy and higher-dimensional
curvature require separate treatment. We use that question and its connection
interpretation. We do not claim novelty for completing the square, matrix
currents, spin-current density-functional theory, or helicity projectors.

The `web` subdirectory was examined, including OpenAI family 262's sharp matrix
Lieb–Thirring and equality-classification statements. That family supplies the
predecessor's spectral input. None of its deep spectral theorems is required by
the new torus proof. The new paper is self-contained apart from standard Fourier
analysis, elementary Hilbert-space facts, and finite-dimensional matrix algebra.

## Proposed new contribution

1. An explicit sharp curvature cost in the constant Clifford current class,
   including exact noncommuting extremizers.
2. An anisotropic bound within a uniform additive `mρ/4` of the quadratic
   optimum, an exact small-current cusp, and equality at integral `sum|a_i|`.
3. A complete all-density isotropic constrained-search reduction to a scalar
   capacitated signed-radius problem, with a converse that recovers every
   prescribed matrix component.
4. Existence, finite support, filled-interval structure, and an attained
   two-variable dual certificate.
5. The exact dilute shell interpolation, its sharp capacity criterion at larger
   density, and a classification of Fourier-diagonal dilute minimizers.

The anisotropic nuclear-norm lower bound is included as a useful general lemma.
It is not separately presented as a major priority claim.

## External comparison

Primary-source searches on December 1, 2026 included:

- `"non-Abelian" "current" "constrained" kinetic energy torus Clifford`
- `"spin current" "Rashba" "kinetic energy" constrained search`
- `"Clifford" "spin current" "kinetic" torus`
- `"constrained search" "spin current" kinetic energy uniform`
- `"Rashba" "noninteracting" "kinetic energy" spin current functional`

Read sources included Abedinpour–Vignale–Tokatly, arXiv:0902.0374 (including
its full HTML), and Gupta–Singh–Bosse, arXiv:1310.5180 (PDF). The first develops
non-Abelian gauge/current and invariant-vorticity methods; the second studies
ideal Weyl-coupled gases and their helicity spectrum. These are clear antecedents
and are credited. No matching full matrix constrained-search formulas were
located in the inspected material. This bounded search does not certify
historical priority and does not establish external consensus that the result
is a breakthrough.

## Review checkpoints

- **Normalization:** torus measure has total mass one; Fourier eigenfunctions
  have modulus one; total particle number is `mρ`; momenta are integer vectors.
- **Occupation constraint:** explicit axis blocks have maximal eigenvalue at
  most `ρ`; shell reconstruction has eigenvalues `2n_±/N_s`; zero capacity is 1.
- **All states:** translation averaging preserves prescribed constant fields and
  kinetic energy, so the result is not restricted to initially diagonal states.
- **Converse:** complete lattice-shell moment identities recover `R = ρI` and
  each matrix equation `J_i = ρa C_i`, not only their traces.
- **Existence:** a bounded-energy minimizing sequence retains both moments by
  quadratic tail bounds; diagonal compactness gives a minimizer.
- **Finite support:** a strict three-point exchange excludes unbounded occupied
  tails and all internal vacancies.
- **Duality:** the line joining the two occupied boundary parabolas gives an
  exact global certificate, including all lattice nodes beyond finite test ranges.
- **Signed radii:** positive and negative helicity are separate capacities;
  negative prescribed current is covered by reflection.
- **Scope of equality classification:** only Fourier-diagonal minimizers are
  classified; translation invariance of every original minimizer is not claimed.
- **Curvature scope:** the trace-absolute commutator bound is asserted only for
  constant Clifford connections, not for arbitrary fields.
- **Scaling:** a growing torus at fixed normalized `ρ` keeps particle number
  fixed; no fixed-density thermodynamic limit is inferred.
- **Proof status:** complete mathematical proof, exact finite checks, and
  numerical independent LP checks are distinguished. No Lean completion claimed.

A preliminary shell-orbit justification using a maximal coordinate was
replaced before delivery by the correct count `2^j binom(d,j) ≥ 2d` for a vector
with `j` nonzero coordinates. The formula itself was unchanged.
