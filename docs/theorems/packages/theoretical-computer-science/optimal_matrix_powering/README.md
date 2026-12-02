# Optimal joint arithmetic exponent for matrix powering

- `matrix_powering.tex` — complete mathematical report, with all proof details and source links.
- `matrix_powering.pdf` — compiled nine-page report.
- `verify.py` — standard-library reference checks in exact prime-field arithmetic. These are deliberately schoolbook implementations, not implementations of the assumed fast matrix multiplication algorithms or the fast deterministic Frobenius-form algorithm.
- `verification.txt` — output from executing the verification script.
- `sources.md` — repository inspection record, premises, and scope.

Reproduce the PDF with `pdflatex matrix_powering.tex` (run twice or until references settle). Run `python3 verify.py` to reproduce the checks.

Main conclusion (conditional on the stipulated catalogued results): for k >= 2, formal arithmetic complexity of an n-by-n matrix raised to k is n^(o(1)) times (n^(9/4) + n log_2 k), uniformly in k. The total-gate upper bound retains the indicated subpolynomial overhead; it is not a constant-factor tight theorem. Essential multiplication/division complexity has a sharper long-power upper bound. Actual finite-field inputs and integer bit complexity are treated separately. The new proofs are human-readable, not mechanically formalized; no claim of publication priority is made.
