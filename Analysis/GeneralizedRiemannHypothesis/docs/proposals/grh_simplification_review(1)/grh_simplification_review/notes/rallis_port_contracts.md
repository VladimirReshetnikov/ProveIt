# Port contracts for the exact cutoff Rallis bypass

This is a migration specification, not compiled replacement Lean. Source pins and hashes are in `rallis_audit/rallis_source_manifest.json`.

## Contract A: exact finite cutoff

Readable types and normalization should be preserved. For spaces S of rank n and T of rank M, characters a,b, a finite set A, and f in `𝒮 (S.hom T)`, prove:

```text
2 * card n < card m
projOn (S.hom T) A f = f
A.Finite
    ⟹ ∃ f', ∀ g,
        weilMatrixCoeff b f f' g =
          if g.2 ∈ localLevel n A then weilMatrixCoeff b f f g else 0
```

The point g ranges over the full adelic source group. The support cutoff is on its finite part. Do not replace the equality by an estimate or change its coefficient one. A need not be conjugation stable because the current `localLevel`, idempotents, and `conjClosure` conventions already enforce the paired support.

Compact witness: `Lib/SiegelWeil/RallisInner/SharpData.lean245–278`.

The available readable low-level APIs include:

| Compact name | Readable name/location |
|---|---|
| `finHeisOp` | `Space.finHeisenbergOp`, `Weil/Construction/AdelicRepresentation.lean966` |
| `finHeisOp_comm` | `finHeisenbergOp_comm`, `Weil/Construction/VacuumProjections.lean357` |
| `finHeisOp_projOn` | `finHeisenbergOp_projOn`, same file389 |
| `dataInner_finHeisOp` | `dataInner_finHeisenbergOp`, same file111 |
| `projOn_ω` | `projOn_omega`, same file627 |
| `normNegOne` | `Weil.normNegOne`, `Adelic/Unitary/ComponentsAndBlockSums.lean497` |
| `finMultiplier_onHom_left` | same name, `Weil/DualPair/FiniteAction.lean151` |

## Contract B: zero theta lift implies zero real pairing

Assume F is sharp for J off S0 with mass c, y is rapidly decreasing and J-invariant, v is a real Weil vector, M>2n, and its lift by f=v⊗F vanishes. Prove for every rapidly decreasing y':

```text
∫ x, fockInner v (realPairWeil γ γ' (x,1) v)
       * S.petersson y' (fun g => y (g * (x,1))) = 0
```

Use original `inner_product_formula` with f clean and arbitrary f', the cutoff theorem on finite A⊆S0ᶜ, and `tendsto_partialIntegral`. The original formula explicitly allows arbitrary f' (readable Doubling524–531), so no cleanliness condition for the dual datum is missing.

No boundedness claim about f'_A as A varies is required. Prove dominated convergence on the original integrable coefficient times the set indicator.

## Contract C: retain the exact public Gram/injectivity theorem

Keep `rallis_inner_product_cosetTerm`'s current statement, including:

```text
∃ A ≠ 0, ∀ a b ... (hF : IsSharp b S0 F J c),
  ∀ y : S.Form e, HasLevel y J →
  let L := formLift ... (integrated ... v F)
  (L y = 0 → y = 0) ∧
  ∀ y', HasSum
    (fun q => A * c * cosetTerm M b S0ᶜ y' y q)
    (T.petersson (L y') (L y))
```

The nonzero factor A remains the same volume times real edge integral. Establish injectivity via Contract B. Establish HasSum by partitioning the *integrable actual scalar pairing* into cosets and evaluating each partial integral by sharpness. No l1 norm of the bare vacuum coefficient is needed.

This leaves `singleLift_injective` and `exists_hasSum_rallisTerm_inner_singleLift` almost unchanged.

## Contract D: compare two existing Gram forms

Retain and use the current readable theorem:

`EqualMultiplicities.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm`.

Feed it the triangle first-lift Gram form on Y0 and the auxiliary single-lift Gram form on Wj. It returns one p in `D.heckeAlgebra` giving both normalized forms. Then use `det_heckeOnGood_eq`, `normDet_sq_eq_pow_mul_det`, and the existing triangle product identity.

The p's can depend on the twist and j. They need not form a universally defined endomorphism on every inner form. Keep exact normalization by the finite matrix cardinality, level index, and twist factor in the HasSum contracts.

Remove `liftSeries`, `rallisOperator`, `rallisOnGood`, and their wrappers only after this change compiles. A local list of Hecke operators replaces the old `rallisProduct` inside the chain proof.

## Contract E: scalar rank-one Euler product

The CM character-lift norm must be derived directly from partial integrals. First prove the rank-one local HasSum formula over a conjugate pair, then multiply it over a finite stable set of places using the coset partition identity. Take the limit using the already available Hecke Euler product convergence and integrability. Preserve both numerator real-zeta factors and denominator Hecke factors.

Compact implementation witness: `New/Exchange/CharacterLiftNorm.lean197–231` and `Lib/SiegelWeil/RallisInner/SharpData.lean485–511`.

This removes the last substantive need for `vacuumSum` and `rallisSeries_const`.

## Four client families to migrate together

1. `Lib/SiegelWeil/RallisInner/SharpData.lean`: general zero-lift, real convolution, and exact norm formula.
2. `New/Determinant/Norms/AdjointThetaLift.lean`: principal-form one-lift injectivity and Gram sums; remove universal operator wrappers.
3. `New/Spanning/Multiplicities/EqualMultiplicities.lean` plus `New/Determinant/Chain/NormOfChain.lean`: compare the actual two Gram forms and feed the returned Hecke operators into the determinant chain.
4. `New/OneLift/HeckeValues/CharacterLiftNorm.lean`: scalar rank-one Euler product and character norm identity.

Afterwards rehome the few coefficient and coset definitions, drop the old imports, compile the full endpoint theorem closure, and check endpoint axioms. Treat the compact implementation as a source-backed model for a port, not as evidence that a port into the readable snapshot has already been checked.
