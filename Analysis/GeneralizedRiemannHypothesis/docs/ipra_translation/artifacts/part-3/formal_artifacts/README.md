# Object proofs for packet logarithms and raw product comparisons

With Lean 4.32.0 and Python 3, run `python3 replay.py`. The `LEAN` environment variable may point to the executable. All project modules needed for this build are included. The build uses Lean's bundled Std, checks the pinned Git blobs, and audits the kernel dependencies of twelve new theorems.

- LogFloor.lean proves the two floor inequalities for the compiler's logCode, its value at zero, positivity of RiemannIPRA.primeProduct on arbitrary parameters, the two floor inequalities on the literal compiled products, and the signed comparison rule rawSigned.
- UnitDegree.lean proves the full cyclotomic exponent at degree one for every prime-power index, including zero, and all bases p≥2. It includes object-theoretic reductions for division by one, the word for a linear polynomial and the literal coefficient convolution.
- RawEndpoint.lean consumes two object proofs about the actual raw products at the original cutoffs and returns a proof of the exact two-binder sentence RiemannIPRA.GRH.
- upstream/pins.json identifies all copied inputs at commit 29644a22c50a9f8ffff06c90e50f0f97ceb41f64. The license is in upstream/UPSTREAM-LICENSE.txt.
- replay.txt contains the fresh-build output.

The endpoint is a conditional rule. A proof of its two uniform analytic input inequalities remains open.
