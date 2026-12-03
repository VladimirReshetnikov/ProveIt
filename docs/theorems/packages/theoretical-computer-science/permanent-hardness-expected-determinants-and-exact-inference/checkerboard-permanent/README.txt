THE PERMANENT IN A SINGLE CHECKERBOARD COLOR

Read checkerboard.pdf for the nine-page proof. The source checkerboard.tex
includes its diagrams and bibliography. With a standard TeX Live installation,
rebuild the PDF from this directory by running the following command twice.

    pdflatex -halt-on-error checkerboard.tex

The main reduction, Theorem 2, constructs the n by n permanent from a single
coefficient of a square-grid matching polynomial of side O(n). All white-site
and edge weights are fixed. The quantitative consequences in Theorems 1 and 4
take the cited permanent lower bounds as premises. The reduction and the
optimality of its linear side-length overhead are independent of those bounds.

The verification programs require Python 3.8 or later and use only the
standard library. Keep the scripts together and run these commands.

    python3 check_gadgets.py
    python3 check_tiles.py
    python3 check_grid.py

check_gadgets.py verifies individual port signatures using a matching
recurrence on the graph, including the three-gate planar crossover.

check_tiles.py constructs the 50-vertex unit-edge tile and checks all 16
port assignments at eleven integer weights. It contracts complete networks
through order three, including matrices with zero and negative entries.
The five expected permanent values are -3, -1, 0, 13 and 59.

check_grid.py verifies odd path and one-subdivision identities, then extracts
the leading coefficient of actual signed matching polynomials on boxes of side
3, 4 and 5. These cases include white sites of degree one after the deletion.
The file verification.txt contains the output from the three scripts.

The proofs of the uniform layout, the asymptotic bounds and the decision-tree
and semidefinite-lift consequences are mathematical arguments in the paper.
