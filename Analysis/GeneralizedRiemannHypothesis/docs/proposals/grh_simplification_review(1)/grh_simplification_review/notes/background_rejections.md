# Additional background routes examined and rejected

Source revision: `cb598e155abe988e665222b7865f30f2c10bebef`. These are negative research findings, not proposed simplifications or independently verified implementation results.

## Adapted Hodge bases

`src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean:211` already constructs an adapted frame by minimizing divisibility of `det W`. A nonzero kernel vector modulo the Hodge parameter is algebraic, integral, fixed near the identity, and supported on one weight. Replacing its pivot column divides the determinant by the parameter while preserving determinant one and integrality of the coefficient change. The proof occupies approximately 100 physical lines. A proposed Smith normal form replacement loses precisely the requirements that the coefficient change lie in the algebraic closure, be integral, have determinant one, and be fixed near the identity; arbitrary changes over B_dR^+ are insufficient.

## Kisin scalar rings and operator descent

`src/Lib/PadicHodge/Kisin/Bicommutant.lean` defines S_B by commutation with S-linear operators on B^+ that preserve A_max. Its coordinate extensions establish membership, Frobenius stability, density, and divisibility. An explicit completed ring S[E/p][1/p] would be mathematically natural; the source itself describes this closure interpretation in `FrameTheorem.lean:762`. But the existing operator extension, boundedness, and density arguments would have to be proved again for completed tensor products. No net simplification was established. In particular, merely renaming this ring does not justify deleting the 478-line file.

`PeriodMatrixBasis.lean:475–674` already packages the S-lattice by a general free-finite criterion: bounded rank, p saturation, z regularity modulo p, and adic separation. The hard further step is density with uniformly bounded denominators; it yields divisibility of all row evaluations and then nonsingularity of the spanning matrix. A generic faithful-flat descent slogan does not replace this estimate over the non-Noetherian A_inf ambient ring.

## Prime-degree Grunwald versus direct Kummer extensions

`src/Lib/ClassField/Grunwald.lean` is used to make prime-degree CM steps with a prescribed tame local character, including control at all primes of residue degree greater than one. Replacing this by Kummer weak approximation would require the appropriate roots of unity and compatible global ramification control. The base field only has a primitive 5040th root of unity. The consumers allow arbitrary prime divisors of auxiliary local degrees, not just divisors of 5040. Thus root availability cannot be silently assumed, and prescribing one completion alone does not supply the needed global step. Restricting all prime degrees was also already discussed negatively in the previous Kummer review.

## Bloch–Kato cocycle continuity

`src/Lib/PadicHodge/BlochKato.lean:311` obtains continuity modulo p^m by applying the existing Hodge–Tate frame theorem to the extension representation defined by a crystalline cocycle; matrix entries are continuous and vanish at the identity. This is approximately 43 lines. Redefining crystalline cocycles to mean continuous crystalline cocycles removes the immediate continuity theorem but would require reestablishing the exact rank formula and reduction/corestriction interfaces. It does not eliminate the Hodge theory used elsewhere.

## Proper and smooth base change

The proper-base-change files implement a genuine theorem for the repository’s particular functor-category cohomology using absolutely integrally closed test rings and spaces of places. Replacing those statements by a citation to classical étale proper base change is not a formal simplification unless one proves a comparison between this cohomology and the cited theory. That comparison was not supplied. The small algebraic flat-base-change file already uses the standard representable case, naturality, exact sequences, and a five-lemma argument.

## Point classes and a weaker degree functional

`src/Lib/Cohomology/WoodsHole.lean:214` consumes only a linear functional sending the Hodge–Tate image of every point class to one. The source obtains it from independence of distinct point classes, not from independence of all geometric points. This weaker consumer is a legitimate interface observation. However, replacing `PointClass/LinearIndependence.lean` by an integration or degree map would require proving compatibility of that map with the repository’s Hodge–Tate map. The current proof deliberately avoids trace/duality formalism and proves nonvanishing using projective space and generic finite projection. Without a concrete shorter construction of the compatible degree functional, this is not a defensible large new proposal.

## Scope of these findings

These exclusions are based on source reading and mathematical analysis. They are not claims of minimality: a better proof may exist. They establish only that the obvious substitutions above did not supply a complete, demonstrably shorter chain at this revision.
