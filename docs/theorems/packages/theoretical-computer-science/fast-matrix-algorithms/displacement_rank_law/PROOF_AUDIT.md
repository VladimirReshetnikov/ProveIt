# Proof audit

## Dependencies

R: exact rectangular multiplication exponent over Q (formal division-free identities), accepted per the request. P: catalogued low-rank chain theorem, including rank-adaptive integer condenser and rectangular elimination. Theorem 1.2 (determinant/inverse upper) additionally uses the established structured application bound. No new direct-sum asymptotic tensor rank statement is required. All new reductions are proved in the manuscript.

## Upper bounds

- The four-track compiler produces Δ(E) exactly. Only shifts, copying, and negation are needed to form it. All intermediate dimensions are at most 4n, so the square chain theorem applies by padding.
- Stein displacement is invertible by diagonal prefix sums, including when E is full rank.
- The generator output is exact-width, including q=0. Materializing Δ(E) uses one rectangular multiplication of exponent W(1,ρ,1).
- For heterogeneous shapes, the explicit Wronskian seed is an integer and its power exceeds the coefficient ℓ¹ norm of every relevant minor. Sparse endpoint actions and the residual term cost no more than the closing and chain edges. At the interior cap the dense-product fallback handles q greater than the bottleneck. The generator guarantee at the boundary ρ=h uses rank recovery on the now explicit displacement.
- The Schur recursion uses commutator generators plus first columns. The leading and trailing generators each grow by at most one per recursive depth. Both principal block and Schur complement are SPD. The inverse generator at a node has the same width as that node's commutator generator, so rank does not accumulate across siblings. The classical application theorem gives Õ(n(r+log n)^(ω−1)); this is no greater in exponent than generator recovery. At the bottom, dense SPD block elimination uses no zero pivots.

## Lower bounds and endpoints

- Invertible unipotent factors encode a symmetric cross block UV; all independent variable arrays are integer. λ is a free integer parameter on a Zariski-dense inequality domain, not a value dependent on the differentiation variables. The rank bound is 1+4k and the condition number bound is 5/3.
- The disjoint-entry baseline perturbations force Ω(n²) input accesses, including for a scalar determinant. The rank promise uses a constant bound of at least 5 at ρ=0; rank-one and rank-two promise classes are not classified.
- Above the quadratic threshold, generator decoding and determinant/inverse readout have strict overhead gap W(1,1,ρ)−W(1,ρ,ρ)=(1−ρ³)/(4ρ). The endpoint ρ=1 follows by subpromises and continuity; for generator outputs its exact width (or actual-rank-proportional width) is crucial.
- The determinant derivative uses independent symmetric block entries, including the correct factor of two off the diagonal, and derivatives of the cross-block subtraction. The inverse subblock T is invertible by SPD. The recovered outputs are bilinear, so bounded-degree division elimination is valid even though the determinant itself is high-degree.
- The finite generic branch argument permits equality or order tests and division on the promised integer domain, without silently assuming polynomial straight-line input programs.

## Checks and limitations

`verify.py` performed 1,119 finite exact checks, including symbolic determinant derivatives and the Schur recursion. This is not a Lean formalization, an asymptotic performance benchmark, or independent confirmation of R or P. Unit-cost unbounded rational arithmetic and large integer seeds are substantive restrictions. No corresponding bit-complexity or numerical-stability claim is made. No lower bound for general Boolean verification, or arbitrary generator width at full rank, is asserted. No exhaustive priority claim is made.
