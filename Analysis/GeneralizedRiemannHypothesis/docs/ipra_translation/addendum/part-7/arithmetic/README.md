# Literal polynomial masks and canonical words

Run the following command with Lean 4.32.0 and a ProveIt checkout containing the part-5 translation files and the Lake dependencies pinned in the project.

    python3 arithmetic/replay.py /path/to/ProveIt

The script verifies the root Git blob hashes and the supplemental file hashes in inputs.json, builds the relevant root targets, and builds 40 supplemental modules from source in a fresh temporary directory. It checks all 16 audit declarations in the four new modules. Their results construct Prf PRAAx derivations. The printed axioms concern the Lean host. replay.txt records the successful run. The script also accepts --lake /path/to/lake.

PolynomialMasks.lean reads the compiled variable-degree divisor, product, and irreducibility tests. RadixWords.lean proves canonical digit reconstruction, extensionality, and joining and splitting blocks. PackRows.lean constructs arbitrary finite modular coefficient words and verifies each prescribed coefficient. EqualDegree.lean proves that if a positive-degree canonical monic divides an accepted irreducible monic, both labels have the same degree and word. The mathematical statements are in section.tex.

Run python3 arithmetic/peel.py for the independent finite replay of the two-row Bézout and residual argument. Its output is in peel.txt. It checks the bounds and matrix identities dynamically, including monic targets outside the cyclotomic family. This last program is a finite replay of the paper argument.
