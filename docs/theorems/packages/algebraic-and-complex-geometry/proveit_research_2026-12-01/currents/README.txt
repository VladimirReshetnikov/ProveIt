UNIFORM CONTINUUM COMPARISON FOR MATRIX CURRENTS

Main manuscript: matrix_current_continuum.tex / matrix_current_continuum.pdf

Main result. For constant positive-definite matrix density R and arbitrary
Hermitian constant currents J on the normalized torus, let F be the exact
fermionic kinetic constrained search and H its continuous-momentum version.
Then H - d tr(R)/12 <= F <= H + d tr(R)/4. The upper numerical coefficient
is optimal in every dimension; the lower numerical coefficient is optimal
already in dimension one. No commutation or current-size restriction is used.
The manuscript proves attained matrix duals and a unique compact continuum
Fermi projector. For isotropic Clifford currents it proves the exact signed
radial formula, a |r-r_c|^(1+1/d) singularity in every d>=2, and a quantitative
high-density transfer to the torus.

Build (standard TeX Live installation):
  python3 verification/verify_currents.py
  python3 verification/make_figure.py
  latexmk -pdf -interaction=nonstopmode -halt-on-error matrix_current_continuum.tex

Python dependencies: numpy, scipy, sympy, mpmath, matplotlib.
Verification report: verification/verification_report.json.
Figures are generated from proved formulas, not numerical fitting.
No Lean proof is claimed. Numerical LP checks use floating-point dual checks
with recorded residuals; only the finite tent and symbolic derivative checks
are exact. The general results are justified by the written proofs.

Source dependence and novelty. The source question and torus functional come
from the ProveIt Clifford-current package and the matrix Lieb-Thirring web
family 262. The new comparison and phase formula are proved without assuming
an upstream sharp inequality. Familiar annular Rashba Fermi seas are credited
to the existing physics literature; they are not claimed as a new discovery.
The repository comparison did not find the uniform arbitrary-matrix bracket
or the all-dimensional constrained-current singularity among its 160 packages.
This is not a certification of global literature priority.
