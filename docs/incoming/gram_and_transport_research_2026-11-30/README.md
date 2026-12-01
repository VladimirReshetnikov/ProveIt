# Two research extensions: integral Gram recovery and sharp simultaneous transport

Prepared for Vladimir Reshetnikov, November 30, 2026.

## Start here

The principal result is in `gram_factorization/gram_factorization.pdf` and its complete LaTeX source. It develops a direct algorithmic extension of the accepted Anthropic lattice theorem.

The companion `sharp_transport/sharp_transport.pdf` gives a sharp transport law discovered while investigating the optimal-transport direction in OpenAI's collection. Its proof uses earlier coupling machinery, with the repository result serving as motivation and comparison. The two results are independent.

## Principal theorem

For a positive definite integral n-by-n matrix G, put Delta=det(G), let beta be its binary input length, and permit c extra rows. All integer matrices B of shape (n+c)-by-n satisfying B^T B=G can be listed modulo signed permutations of rows in quantum time

    poly(beta+n+c+log(1/epsilon)+2)
      * 2^O(log^2(n+c+2)+log^2(Delta+2)+c^3+c^2 log(Delta+2)).

Every reported matrix is valid. With probability at least 1-epsilon, the complete list is returned. The accuracy is specified by an integer k with epsilon=2^(-k).

If Delta is polynomial in n and c is polylogarithmic in n, this is quasipolynomial time, with polynomial dependence on entry bit length. The theorem assumes the accepted `QL.Minimal.RotationTheorem` at Anthropic commit `487d55985d80f85f6b749248c513ec43eae38336`. No quantum computation was run during this task.

The proof enumerates finite discriminant subgroups, primitive saturations, bounded-height complements, and unimodular gluings. It then invokes the promised source algorithm with a hard timeout and accepts only exact certificates. The weaker promised rotation theorem suffices; the stronger unit-vector theorem is an optional alternative.

## Transport companion

For d>=2 and p>1, let R(d,p,eta) be the best possible worst-pair expected transport cost under one common coupling of all probability laws, after normalizing each pair by its optimal p-Wasserstein cost and truncating at eta. The companion proves

    R(d,p,eta) = Theta_{d,p}(eta^(1-1/p)).

For squared distance the sharp rate is sqrt(eta). The upper bound extracts an endpoint tail estimate from Li and Anantharam (2019); the lower bound adapts their antipodal-circle obstruction. Their construction and obstruction are explicitly credited. The exponent was already present in their intrinsic-circle upper bound. The proposed extension is the matching law for all Euclidean probability measures, with one coupling working at every cap and every p>1.

## Research and novelty status

Both papers contain full mathematical arguments relative to their stated inputs. Independent in-session mathematical reviews found no correctness gap. Targeted primary-literature searches did not locate the precise displayed extension theorems; this does not certify worldwide priority, peer review, or the status of a field-level breakthrough.

Classical ingredients are identified rather than claimed as new. The quantum source theorem is accepted as requested and was not locally rebuilt. The new theorems are not supplied as completed Lean formalizations. The archive includes a formalization blueprint and exact computational checks with their actual scope stated.

The requested noncomputable thermal-equilibrium direction is absent.

## Contents

- `gram_factorization/gram_factorization.tex`, `.pdf`: main paper and proof.
- `gram_factorization/code/`: exact small-instance reference implementation, independent factor enumeration, and validation results. This code uses a classical exhaustive substitute for standard-lattice recognition; its runtime is not the quantum theorem's runtime.
- `gram_factorization/formalization/blueprint.md`: precise formalization tasks and proof interfaces.
- `gram_factorization/sources/`: pinned upstream statement file, source manifest, and upstream Apache-2.0 license.
- `gram_factorization/verification/`: independent mathematical review and PDF build/inspection report.
- `sharp_transport/sharp_transport.tex`, `.pdf`: companion proof and attribution.
- `sharp_transport/verify_cycle.py`, `cycle_verification.json`: exhaustive integer checks of the finite sign-cycle construction.
- `sharp_transport/verification/`: independent mathematical review and PDF build/inspection report.
- `source_manifest.json`: repository pins and primary literature.
- `build.py`: compile both PDFs with a working standard LaTeX installation.
- `SHA256SUMS.txt`: checksums for the packaged files.

## Reproduce the finite checks

Install Python 3.10 or newer and SymPy, then run:

    cd gram_factorization/code
    python3 validate_examples.py

From the archive root, run:

    python3 sharp_transport/verify_cycle.py

These finite computations check exact identities and finite enumerations. They do not prove infinite analytic coupling existence or verify the upstream quantum formalization.

## Rebuild the PDFs

With a normal TeX Live installation that includes the packages used in the sources:

    python3 build.py

The script runs three passes for each document so the contents and cross-references settle. The PDFs in this archive have already been compiled and visually inspected.

## Source roles

- Anthropic: direct proof dependency for the principal algorithmic result.
- OpenAI family R374: motivation and comparison for the transport companion.
- AxiomMath: inspected in the initial research survey; no theorem from that repository is needed in either final proof.

No GitHub repository was modified by this work.
