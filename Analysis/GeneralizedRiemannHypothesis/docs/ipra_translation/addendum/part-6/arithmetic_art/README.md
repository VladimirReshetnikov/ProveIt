# The first cyclotomic layer in ConciseIPRA

The main declaration is `GRHPort.PacketRootCount.first_layer_closed`. Its result type is an empty-context derivation in `PRAAx` of the closed sentence `firstLayerSentence`. For the prime offset s and degree offset h it states that acceptance of the repository's prime mask at p=s+2 implies

    rootDegree(h+1,0,0,1,p,1) = gcd(h+1,p-1).

The rule `packet_gcd` operates in arbitrary contexts at arbitrary terms. It has exactly one object premise, acceptance of the prime mask. The formula is for the first layer k=1. The proof is independent of Dirichlet GRH.

## Proof modules

- `RisingMoments.lean` proves divisibility of every mixed rising-factorial moment in the triangular range, and computes the nonzero-residue power moments at all applicable exponents.
- `FieldTrace.lean` proves both evaluations of the geometric sum on the full rectangle. The row filter uses the original Fermat and Euclid theorems. It accepts arbitrary positive integer bases with the necessary residue conditions.
- `PacketRootCount.lean` translates the literal scan in reverse word order, applies the trace and the gcd descent, and universally closes the theorem.

## Kernel replay

Use a ProveIt checkout at the documentation snapshot `d97f9ca4d86369358c8fd71c5f109a245ac1f305`, with its original root Lean 4.32.0 toolchain and locked Lake packages. From this directory run

    python3 replay.py /path/to/ProveIt

The optional `--lake /absolute/path/to/lake` selects the executable. The replay validates the consumed project and supplemental sources, invokes the original project targets, and compiles the required part-5 compatibility modules and all three new modules into a fresh temporary directory. It verifies twelve kernel axiom audits and rejects a proof placeholder. `current_git_blobs.json` records the verified 49 root files. A replay can use an installed dependency cache.

For comparison, the program also supports ProveIt's part-5 baseline `ccf0d9a5882726d5aa249585711ced3ee9b2c26b`. That checkout predates the inclusion of part-5. Supply its unchanged files separately:

    python3 replay.py /path/to/baseline --part5 /path/to/part-5

`current_replay.txt` records the exact documentation-snapshot verification. That run used a fresh projection of the 49 root files authenticated against the commit, a fresh Lake build of the necessary root modules, and the locked third-party dependency cache. It rebuilt all 40 supplemental modules and passed all twelve audits.

The baseline and the documentation snapshot differ at two of the 49 root-source inputs, the proof bodies in `Fermat.lean` and `Primes.lean`. The exact endpoint, PR symbols, and object calculus inputs agree. `replay.txt` records the baseline run. The host axioms in the transcripts describe the Lean construction of the object proof. The object axiom family is `PRAAx`.

## Higher-power examples

The paper's higher-degree injection uses the true cofactors of every distinct accepted monic irreducible of degree dividing k. For the recorded examples the program independently enumerates all such labels by monic division, builds the cofactor matrix and verifies a supplied left inverse in the prime field.

    python3 higher_budget.py --verify budget_examples.json
    python3 higher_budget.py

The second command generates and checks all 28 certificates afresh and rejects a corrupted row. The examples cover seven prime/degree pairs and k=1,2,3,6. The general higher-layer object theorem remains a separate obligation.
