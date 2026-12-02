CUBIC RANK FLUCTUATIONS — REPRODUCTION

cubic_rank_fluctuations.tex is a complete standalone paper. It loads
cubic_laws.pdf, which is included and can be regenerated.

  python3 verify_cubic.py --max-n 6
  python3 make_figure.py
  pdflatex cubic_rank_fluctuations.tex
  pdflatex cubic_rank_fluctuations.tex

The verifier needs SymPy and mpmath. The figure script also needs Matplotlib
and NumPy. The bundle-level reproduce.py supplies the recommended workflow.

The finite verifier enumerates all zero-constant Boolean quadratics Q in each
dimension n=3,4,5,6 and computes the exact signed sum of Q+x1*x2*x3. It compares
the entire histogram with the exact finite-mixture formula, including the
zero-constant sign bias. Integer bit operations and rational arithmetic are
used for these checks. The symbolic section checks the moment polynomial
through order 16 and the zero-mass coefficients exactly.

The limiting measures and their displayed decimal values are evaluated at
high precision with mpmath. These calculations are diagnostics, not certified
interval arithmetic. The infinite-series and limiting claims are proved in
the paper. No elliptic curve ranks are computed by this script; arithmetic
realization comes from the explicitly accepted ProveIt theorem.

verification.json is the recorded output, including finite histograms and
the first displayed atoms of both limiting laws. The exact infinite law is
specified in Definition 3.1 of the paper.

