# Independent review of the selected mathematical sections

Reviewed files: `output/grh_simplification/sections/finite_sampling.tex` and `cm_symbol.tex`.

Source pin: `9f4baafefb9e7b63eddc520f55747daf0ed20623`.

This was a paper-level mathematical and source-interface review. It does not independently certify the reported Lean compilations or a full integration build.

## Finite Schur sampling

**No fatal mathematical error found.**

The abstract exact-norm proof is correct: applying rank-one reconstruction to `(A_j x,y)`, with `j` attaining the finite maximum, uses both contraction assumptions and gives `M(x)ν(y) ≤ M(y)ν(x)`. Symmetry proves equality. Reconstruction with an x satisfying `ℓ(x)≠0` proves separation without requiring continuity of ℓ.

The maximal-minor proof gives an exact Gauss basis over an arbitrary valued field. Choosing the maximum absolute value of the finitely many full row determinants makes every coefficient given by Cramer's rule integral. Selected rows return the coordinates and give the reverse norm bound. There is no compactness or completeness assumption hidden here.

**Small exposition fix:** the finite-Auerbach theorem should either define the maximum of an empty family as 0 or exclude the zero-dimensional/empty-family edge. The theta application has a nonzero reference section and a nonempty finite quotient, so this does not affect the application.

### Source normalization

The source `IsAppellHumbert.sum_shift_mul_shift` gives

    d Σ_s (U_{-a_s} y)(z) U_{a_s}x = |H| x(z)y.

Thus the manuscript's `B_s=(d/|H|)U_{a_s}` is the correct normalization, not its reciprocal. The source good-reduction torsion condition and `isUnit_natCard_dualLattice_quotient_of_nsmul_mem` make `|H|` a valuation unit. The valuation inequality `|d|≤1` is sufficient for contraction. No use of the extra identity `|H|=d²` is required by this adapter.

`IsAmpleType.thetaNorm_thetaShift` supplies the required isometries. In the larger-lattice case, the manuscript proves that the smaller-space section belongs to the ambient theta space by applying reconstruction with the common nonzero f before restricting the ambient norm. This discharges a real boundedness/type issue that would otherwise be missing. The inclusion of dual lattices and the shared torsion-killing integer are in the same direction as the current proof of `exists_smul_thetaNorm_eq`.

### Attained balls and reductions

Taking α to be an actual nonzero sample of f, with `|α|=M(f)`, correctly gives the exact scaled Gauss formula. It follows that the closed attained-radius ball is free of rank d, the strict ball is exactly `m B`, and the quotient is a d-dimensional residue vector space. The manuscript explicitly excludes arbitrary real radii over a nondiscrete valuation ring; this is necessary and correct.

The reduction argument requires only the source's surjectivity of the ball map and of the residue-ring homomorphism, plus the strict-ball kernel characterization. It does not require W to be finite. Its quotient/scalar adapters remain an integration task, as the manuscript says.

The coordinate reduction argument is sound: every translated normalized row is integral and primitive because shifts and inverse shifts preserve the ball. Quasi-periodicity makes it proportional to a covering normalized row; primitive witnesses in both directions force the proportionality scalar to be a valuation unit. Finitely many covering rows suffice for the reverse strict inequality, while the exact Gauss coordinates handle extra integral rows in the forward implication.

The explicit orbit-module certificate is correct. The integral scalar `d/|H|`, the sampled maximum, and the unit phases of composed dual shifts are all accounted for.

## Direct CM splitting-character symbol

**No fatal mathematical error found.**

I rechecked the exact hypotheses and statements of `exists_sign_eq_principalIdele_mul_adeleNorm` and `upsilon_eq_prod_mul_of_v_eq`. The former has precisely the sign-product versus finite-Artin-kernel equivalence used in the manuscript. The latter only requires equality of finite valuations, which holds for the full principal idele and its finite part. It has the archimedean factor on the side used in the proof:

    υ(full a) = phase(a) υ(finite a).

The principal value is 1, and the chosen phase is e=±1, so the finite value is e^(-1)=e. The norm factor cancels by `υ(bar z)=υ(z)^(-1)`. This establishes the general finite formula without any full-idele norm-kernel assertion.

For a self-conjugate full idele, its infinite components are real and nonzero; the same LocalFactors formula gives the product of their signs times the finite Artin character. The source CM-type restriction identifies the relevant embeddings of F once each, so there is no missing square or doubled sign factor.

The local uniformizer deduction retains the original conditional splitting-character hypothesis and does not add an unramifiedness assumption on E/F. It uses a nontrivial local Artin symbol, unique-place support, and `q²=1`; no unstated parity calculation is needed.

**Formatting fix:** the opening source citation in `cm_symbol.tex` nests a `src` hyperlink inside an outer `href`. Remove the outer hyperlink to avoid nested PDF links. This does not affect the mathematics.

## Claim discipline

The sections distinguish proved paper arguments, compiled generic kernels, and uncompiled source adapters. Gross old source spans are not described as measured net reductions. The existing weighted orbit-lattice theorem remains needed by ArcExtension, so no deletion of that shared theorem should be added to the savings claim without another consumer-specific argument.
