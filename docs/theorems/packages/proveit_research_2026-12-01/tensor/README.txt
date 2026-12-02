CRITICAL FACES AND FINITE-COPY TENSOR EXTRACTION

Main files
  critical_faces.tex       Complete mathematical manuscript.
  critical_faces.pdf       Compiled manuscript.
  code/verify_critical_faces.py
                          Exact finite checks and large-n numerical diagnostics.
  checks/verification.txt  Human-readable recorded check output.
  checks/verification.json Full structured recorded check output.
  figures/finite_copy_phases.pdf and .png
                          Standalone figure and its raster preview.

Main theorem
  For every fixed finite positive integer weighted mixture of graph tensors,
  optimal exact extraction of one wire between two terminals satisfies

       Q_n = C_(n mod h) B^n n^(-r/2) (1+o(1)).

  B is the entropy--min-cut variational base. The integer r is the dimension
  of the smallest face of the active cut polytope containing the uniquely
  determined entropy-gradient mixture. Each C_b is an explicit positive
  Gaussian cone probability times a convergent lattice sum.

  The smallest-face qualification is essential at critical boundaries.
  Counting all active constraints gives the wrong logarithmic loss there.

  Universal half-gap: the limit Q_n/B^n always exists, and is either 1 or
  at most 1/2. No mixture in this class has limiting normalized extraction
  strictly between 50% and 100%. A path construction realizes arbitrary
  full-dimensional rational Gaussian cones as the critical limit; an
  explicit three-branch example gives exactly 1/3.

  Under the canonical optimal protocol's output-label distribution, the
  branch-count imbalances converge to independent lattice and conditioned
  Gaussian components. These describe the two different fluctuation scales.

Concrete result
  On a three-edge path with alternative multiplicities 1,4,16, the base B(q)
  is q+20, 4 sqrt(q)+16, or 12 q^(1/3), with transitions at q=4 and q=64.
  Polynomial losses progress from 1 to n^(-1/2) to n^(-1). At a transition
  a zero multiplier produces a Gaussian half factor instead of adding a
  further n^(-1/2) loss. For q=512 all three residues have distinct exact
  leading coefficients.

Prior work and status
  The finite graph-mixture extraction formula and leading entropy rate are
  prior results in tensor_dimension_hierarchies. The uniform-tree periodic
  prefactor and its catalytic consequences are prior results in
  tree_tensor_activation. The present general critical-face classification
  and weighted critical phase diagram extend these results.

  This is an ordinary mathematical proof, not a Lean/Rocq formalization.
  Repository novelty comparison is targeted; worldwide publication priority
  is not established. The proof does not require the stronger Euclidean
  spectral-price theorem, although that work motivated the investigation.

Reproduction
  Python 3 with numpy, scipy, matplotlib:
      python3 code/verify_critical_faces.py
  Faster numerical run:
      python3 code/verify_critical_faces.py --quick
  TeX from this directory, with a functioning TeX installation:
      latexmk -pdf critical_faces.tex
  Or:
      tectonic critical_faces.tex

  The recorded full run passed 95 exact integer comparisons and checked the
  asymptotics through n=2592, with all residues through n=2594 at q=512.
  Computation checks the formulas and examples; it is not a proof of the
  general theorem. The positive lattice-series cutoff error was bounded
  analytically by 1.073e-12 at cutoff 40.
