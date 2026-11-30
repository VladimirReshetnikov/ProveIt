# Replay logs

`current-suite.txt` is the output of `python3 -B verify.py --lean` on the files
as they are now laid out in this directory. It reproduces, line for line, the
results of the three earlier suites listed below.

The other logs are records of the runs made while the report was written, in
three successive stages. They name files by their paths at the time, before
the files were gathered into `code/`, `formal/` and `provenance/`.

| Log | Content |
|---|---|
| `study-1-suite.txt` | First-stage suite: native exponent proof, projection cost, disk checks |
| `study-1-native-proof.txt` | Checker verdicts for the four-variable exponent proof and its two controls |
| `study-1-predecessor-checks.txt` | Rerun of the finite checks of two earlier, unpublished archives |
| `study-2-suite.txt` | Second-stage suite: five-variable iteration proof, endpoint, analytic, disk and theta checks |
| `study-3-rerun-of-study-1.txt` | Third-stage rerun of the first-stage suite |
| `study-3-rerun-of-study-2.txt` | Third-stage rerun of the second-stage suite |
| `study-3-suite.txt` | Third-stage suite: packet scalar proofs and arithmetic, contour and CM checks |
| `study-3-scalar.txt` | Packet scalar proofs with their damaged controls |
| `study-3-lean.txt` | Lean 4.32.0 elaboration of the endpoint files with their axiom reports |
