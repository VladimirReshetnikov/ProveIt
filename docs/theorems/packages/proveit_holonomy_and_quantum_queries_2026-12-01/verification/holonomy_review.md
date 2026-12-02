# Mathematical review of the ring functional

Date: December 1, 2026. This is an internal AI-assisted review by separate derivations, not external peer review or proof-assistant verification.

The complete manuscript was checked against independently derived formulas. No substantive mathematical error remained after two wording corrections: the domain of the momentum operator is twisted H1 (the square has H1 form domain), and the above-unit-mass sinusoidal statement is phrased as attainment of the lower bound, rather than making an unsupported compactness claim about an unattained infimum.

## Points explicitly checked

1. **Gauge boundary condition:** periodic physical orbitals transform to orbitals with boundary twist W*. The current subtraction and kinetic shift have the stated signs. Unitary conjugation preserves the full occupation spectrum.
2. **Coherences:** the lower bound uses Hilbert-valued row factorizations of an arbitrary state. The uniform-density reduction uses diagonal matrix elements of the twisted momentum spectral resolution. Neither step silently restricts competing states to diagonal ones.
3. **Arbitrary density:** the resistance coordinate turns the weighted phase energy into the unit-interval phase problem. The two constructed orbitals within each channel need not be orthogonal; positivity and the channel trace at most one are sufficient for the Pauli bound.
4. **Density zeros:** an H1 square root is continuous. At a zero, the estimate h(x)^2 <= |x-x0| times the squared L2 derivative norm makes the reciprocal-density integral infinite. Cutting there produces periodic H1 orbitals despite nontrivial transport.
5. **Sharp saturation threshold:** equality forces precisely the two nearest twisted modes in the resistance coordinate. Pointwise density and current fix their orthogonal auxiliary coefficients. The channel compression has the stated two-by-two Gram spectrum, so other-channel coherences cannot evade the Pauli condition. The zero-phase endpoint is included.
6. **All fillings:** the quadratic dual polynomial is nonnegative outside a finite lattice interval and nonpositive inside. Interior occupations one and two fractional endpoints attain it. The two candidate widths cover every filling and phase, and the larger branch is exactly the feasible one.
7. **Integer parity:** the all-filling formula reduces to the displayed bulk term plus the phase cost of (-1)^(q-1)W. The transformation W to W* does not change the final phase cost.
8. **Slater condition:** at unit channel mass and positive density, the square matrix of occupied orbitals is h times a unitary matrix. Its current equation forces transport by A, so periodicity forces W=I. A density zero permits the cut construction.
9. **Locality obstruction:** all four pulses are translates of the same bump times one of X,-X,Y,-Y. Permuting them preserves every translation-invariant finite-jet integral. The ordered products are I and -I, giving exactly the claimed gap. All 24 orders were also checked with exact Gaussian-integer matrices.
10. **Sinusoidal profile:** both analytic density integrals, the antiperiodic two-mode matrix, its occupations, and the threshold are consistent with the general theorem.

The recorded rational certificates, independent linear programs, nonconstant-profile diagnostics, and pulse/threshold checks support these derivations. They do not replace the proofs for arbitrary functions and parameters. The phase inequality and gauge framework are established prior art; no historical priority claim is inferred from this review.
