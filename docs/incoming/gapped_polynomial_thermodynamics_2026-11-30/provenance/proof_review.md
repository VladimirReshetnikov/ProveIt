# Proof review and claim ledger

Date: November 30, 2026.

## Review status

This is an internal review conducted by a separate research agent within the same assistant session. It is not external peer review, independent publication-level verification, or a proof-assistant certificate. The review inspected the manuscript, the executable compiler, its tests, and the recorded verification output. The underlying repository formalization was not rebuilt during this review. No compiled Lean proof of the new theorem is supplied or claimed.

The proofs support the stated consequence of the accepted single-fold representation theorem. No unresolved mathematical obstruction was identified in the reviewed construction or the bounded-perturbation argument.

## Claim ledger

| Claim | Basis and verification | Scope / limitation |
|---|---|---|
| A fixed polynomial has a unique complete witness for each halting index and none otherwise. | Accepted single-fold Diophantine representation theorem, OpenAI family 242, at the manuscript's pinned repository commit. | This is the external mathematical premise; finite numerical checks do not establish it. |
| Activated quadratic constraints have exactly the dormant vacuum and the intended active zero tuples. | Case split on the selector, full dormancy constraints, and deterministic nonnegative arithmetic-circuit evaluation. The compiler implements the same constraints. | The general result is proved in the manuscript. Executable checks cover explicitly supplied decidable examples. |
| The Hamiltonian is an integer SOS of degree at most six. | The displayed symbolic identity expresses it as repeated squares of quadratic constraints and their coordinate multiples. SymPy checks the identity and degree on the supplied examples. | Degree refers to number operators; it is at most twelve in creation/annihilation symbols. |
| The ground state and first excitation are known, unique, and have energies 0 and 1; all other energies are at least 4. | Exact division into vacuum, active, and violated-constraint cases. Complete finite low-energy checks are supplied for two toy models. | The toy spectra are not spectra of an instantiated universal Hamiltonian. |
| Compact resolvent and finite heat trace at every positive inverse temperature. | Finite sublevel sets follow from single-fold fibers and the coercive penalty on invalid tuples; the Gaussian majorant proves trace finiteness. | Properness is on the integer occupation lattice, not necessarily on continuous real phase space. |
| Every positive-computable-temperature heat trace has degree exactly the halting set. | Lower reduction: a total positive sum certifies a finite tail and hence a finite halting-witness search. Upper reduction: computable Gaussian remainder plus halting-oracle decisions. | This is a proof about arbitrary-precision computability of one fixed real at each temperature; no experiment or finite enumeration demonstrates it. |
| Fixed-mode families realize every computably enumerable degree. | Apply the full source theorem to the universal c.e. relation in two input coordinates, activate the parameter wire, and repeat the two oracle reductions. | The source's arbitrary-finite-arity statement is needed here. The universal numerical mode count and coefficients are not supplied. |
| Bounded computable self-adjoint perturbations preserve halting-complete heat traces. | Bounded perturbation/min-max estimates; effective vector-valued Dyson series; spectral Jensen lower bound; finite positive trace enumeration. | Uniform strong computability and a supplied computable norm bound are part of the effective assumptions. No operator-norm continuity at time zero is assumed. |
| A noncommuting positive bounded perturbation preserves the known unit gap. | The explicit compressed shift operator annihilates the two protected states and is positive on their complement; a nonzero off-diagonal entry witnesses noncommutation. | The added shift term is not claimed to be a degree-six polynomial. |

## Code-to-manuscript correspondence

The compiler's occupation tuple is ordered `(a, s, witnesses, gate wires)`. This is consistent with the manuscript, which does not require a different ordering. Both numerical and symbolic residual builders include `(1-s)*v` for **every occupation coordinate except the selector**, including the index and all gate wires. Constant gates use `c*s`. Positive and negative polynomial parts are evaluated with nonnegative wires, and their outputs are equated.

The recorded verification run reports eight tests, zero failures, zero errors, and zero skipped tests. It includes symbolic degree and SOS-identity checks. The report expressly records `universal_polynomial_instantiated: false`.

The two supplied examples are `P(a,x)=x-a` and `P(a,x)=x^2-a`. Their represented index sets are decidable. Their complete low-energy enumeration through energy 25 uses bounds proved specifically for those examples. Their four- and five-mode counts are illustrative counts, not numerical values for the universal construction. The code does not solve halting, instantiate the universal polynomial, compute its heat trace, or certify an effective universal occupation cutoff.

## Novelty and final wording

The manuscript appropriately credits prior Diophantine/number-operator encodings, earlier unique-ground-state discussions, and noncomputable partition functions. These broad ideas are not claimed as new. The candidate contribution is their stronger simultaneous normal form: a fixed finite number of modes, degree-six integer SOS data, a known unique vacuum and exact unit gap, compact resolvent, trace finiteness at every positive temperature, and exact c.e.-degree classification of thermal quantities, with a proved bounded-perturbation extension.

Targeted source comparison did not establish an earlier instance of that entire normal form. This does not establish global priority. Suitable final phrasing is “a proved consequence of the accepted source theorem, with a candidate new normal form.” Claims of an externally verified breakthrough, a fully formalized new proof, or an expanded numerical universal Hamiltonian would exceed the evidence supplied.
