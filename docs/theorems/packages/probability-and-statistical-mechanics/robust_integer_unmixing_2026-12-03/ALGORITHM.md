# Exact-real finite-search estimator (pseudocode)

The algorithm requires known upper moment bounds K and either p≥4 or a subgaussian bound. M is the input sample size; κ and ε are used in the guarantee, not in the estimator. Unknown means are handled first by disjoint differences.

```
L0 := ceil(128 K4)   # K4 = K^(4/p) or 4K²
B := largest odd integer <= floor(M/L0)
if B < 1: fail
S[i] := average of outer products in block i, i=1..B
q0(v) := median(v S[i] v^T over i)
h := (B+1)/2
lambda := min eigenvalue over all means of h distinct block matrices
if lambda <= 0: fail
R := 3 max(q0(e_i)) over standard observed coordinates
V := all nonzero integer rows v with ||v||² <= R/lambda and q0(v) <= R

compare(u,v):  # returns the preferred row or TIE
    if u = v or u = -v: return TIE
    if q0(u) > 3 q0(v): return v
    if q0(v) > 3 q0(u): return u
    if q0(u-v) = 0 or q0(u+v) = 0: return TIE
    h0 := sqrt(q0(u-v) q0(u+v))
    r0 := min(q0(u-v),q0(u+v))/max(q0(u-v),q0(u+v))
    if moment class:
        T0 := 16 K h0 r0^(-1/(p-2))
    else:
        T0 := 12 K log(8 e K) h0 log(e/r0)
    T := smallest integer power of 2 >= T0
    d := average(clip((u Y[a])²-(v Y[a])²,-T,T), a=1..M)
    return v if d > 0, u if d < 0, else TIE

for every ordered n-tuple of rows from V forming U with abs(det(U))=1:
    stable := true
    for i=1..n:
        for v in V:
            if det(U with row i replaced by v) != 0:
                if compare(U[i],v) strictly prefers v:
                    stable := false
    if stable: return inverse(U)
fail
```

**Important:** replacements in the stability test need only preserve linear independence, not unimodularity. Testing only determinant ±1 is unjustified. The lower eigenvalue can be replaced by any certified positive lower bound if available; use exact-real operations in the abstract estimator. Enumeration can be enormous. The proof of correctness is in the paper and does not depend on a numerical approximation of these tests.
