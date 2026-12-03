# Proof audit and reproducibility boundary

This is a self-review checklist, not a claim of independent expert review or proof-assistant verification.

| Obligation | Check in the manuscript |
|---|---|
| Central extension normal form, including exponent p² lifts | Section 3 derives the cross terms and carry; the carry polynomial is explicitly interpolated in the prime field. |
| Truncated algebra multiplication without dividing by p | Section 4 uses factorials of exponents < p; ranked binomial Möbius inversion and a disjointness argument establish the identity. |
| Formal identities vs values on finite fields | The reduction U_i^p=U_i is applied only to fixed group coordinates, not to arbitrary circuit inputs. Convolution remains a formal polynomial in the input arrays. |
| No hidden quadratic monomial-table cost | Section 5 uses sparse multiplication by a sum of univariate terms and a falling-factorial recurrence. The number of coefficient states is at most p^k times the reduced monomial count per second argument. |
| Nonmodular block transforms truly near-linear | Section 6 proves the central Fourier, coordinate permutation/phase, radical Fourier, and shift-diagonal Fourier transforms explicitly. A field extension of degree at most p(p-1) suffices. |
| Aggregate block lower bound | I2 is used for the whole direct sum, not just its largest block. Bilinearization costs at most two new rank-one products per multiplication gate. |
| Single scalar lower bound in small characteristic | Reverse differentiation recovers all product coordinates without dividing by degrees. The scalar depends on N input coordinates, absorbing additive O(N) work. |
| Sublinear vs fixed center | Monomial count bound yields N^{1+o(1)} for k=o(d) and polynomial logarithmic overhead for fixed k. |
| Polynomial center example | Active coordinates only: 32s rather than 64s; exact integer inequality 32^32 < 128 * 31^31 certifies 32 H_2(1/32) < 7. The upper bound is not claimed tight in characteristic 2. |
| Unit inversion | Central ideal nilpotence and abelian quotient give polynomial nilpotence index; repeated squaring produces the geometric inverse on nonzero augmentation. |
| Source and model scope | The nonmodular exponent is conditional on two named catalog premises; modular results are unconditional in the specified representation. The exponent is an infimum and allows arbitrary fixed slack. |

Finite tests are separate from proof. `checks.json` lists all tested group parameters and commutator-rank histograms. The test implementation uses only exact prime-field arithmetic; its dense nonmodular routines are not the claimed fast circuit backend. No asymptotic timing conclusions are drawn from finite tests.
