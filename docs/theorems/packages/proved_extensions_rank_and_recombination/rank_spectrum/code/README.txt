Exact arithmetic verification for the rank-spectrum manuscript
============================================================

verify_spectrum.py needs Python 3 and NumPy. It enumerates every homogeneous
quadratic in dimensions 3 through 6, adds the fixed cubic x1*x2*x3, computes
the entire Walsh transform in exact integer arithmetic, and checks the
predicted intrinsic-invariant census. Quadratic-only transforms also enter
the complete bias-set check. All linear terms correspond to frequency
shifts, and constants reverse signs, so the enumeration covers all full
quadratic perturbations. The default run writes verify_spectrum_results.json.

audit_walsh.py is an independently written implementation using only the
Python standard library. It checks 1,240 seeded cases in dimensions 3 through
12, with random quadratic, linear, and constant terms; it also checks
Parseval and the signed first Walsh moment. It prints its JSON report.

Run from any directory:

  python3 /path/to/verify_spectrum.py
  python3 /path/to/audit_walsh.py

No external data or network access is required. These programs check finite
Boolean identities. They do not enumerate the realizing number fields,
calculate elliptic-curve ranks, verify BSD, or replace the general proofs.
