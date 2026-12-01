# Formalization plan

## Status

This is a specification for future Lean work, **not compiled Lean**. No new theorem in this package is claimed to have been kernel checked. The Python program certifies only its listed finite examples by exact integer arithmetic; it does not certify the analytic inputs or asymptotic existence theorem.

The manuscript gives a human-readable proof relative to named repository inputs. A future formalization should expose those inputs as hypotheses of implication theorems until imported proofs with matching statements are available. Introducing global axioms and typechecking deductions from them would not verify the analytic inputs.

The proposed names below describe tasks, not existing Mathlib declarations.

## 1. Finite arithmetic and group layer

Use a prime p, m=(p-1)/2, and the unit group of ZMod p. Assume p≡3 (mod 8), so p-1=2m and m is odd. For interval statements require p>H≥2 and m>1. Represent a/b as the unit a multiplied by the inverse of the unit b.

| Proposed lemma | Exact content |
|---|---|
| Index dichotomy | If d divides 2m and the positive integer 2m/d has no odd prime divisor, then d=m or d=2m. |
| Euler sign selects the order | If a unit t has order m or 2m, its order is m precisely when t^m=1; otherwise t^m=-1 and its order is 2m. |
| Power collision criterion | For units a,b and integer k, a^k=b^k precisely when the order of a/b divides k. |
| Interval injection | If all unequal interval pairs have quotient order m or 2m and m does not divide k, then a↦a^k is injective on [1,H]. |
| Full trichotomy | Modulo 2m, exponent 0 gives the constant map 1, exponent m gives exactly the quadratic-character partition, and every other exponent gives an injective map. |
| Squared ratios generate | If t has order m or 2m and m is odd, then t² has order m. |
| Negation exchanges orders | For p≡3 (mod 4), negation exchanges the possible orders m and 2m. |
| Compact finite certificate | If the prime factorization of p-1 is known and, for every odd prime divisor q, a↦a^((p-1)/q) is injective on [1,H], then all nontrivial interval quotients have index at most 2. |

The compact-certificate lemma must allow repeated prime factors of p-1. The theorem's cofactor r in p-1=2rQ is an arbitrary positive integer. Four supplied examples use distinct prime r,Q; the fifth has p-1=2·101²·269 and explicitly tests a repeated odd prime factor.

A useful first milestone is to compile these finite lemmas and instantiate one numerical example using checked primality and factorization certificates. That would verify a finite instance, not the asymptotic theorem.

## 2. Algebraic number theory layer

For H≥2, a positive reduced rational t=u/v≠1 with u,v≤H, and prime q>H, set

    E=Q(μ_q),  K=E(t^(1/q)),  n=q(q-1).

Prove these statements with their indicated uniformity.

1. A prime ℓ≤H dividing uv is unramified in E. Its nonzero valuation on t has absolute value at most log(H)/log(2)<q. Thus t is not a qth power in E, and the cyclic Kummer extension has degree q.
2. The integral element β=v t^(1/q) satisfies β^q=A=u v^(q-1) and generates K over E.
3. The power-basis and discriminant-tower formulas give

       D_K ≤ q^{q(q-2)} (q^q A^{q-1})^{q-1},
       (log D_K+n)/n ≤ 1+2 log q+q log H.

4. For p not dividing uvq, complete splitting in K is equivalent to

       q | p-1,  t^((p-1)/q)=1 in F_p.

5. For F=Q(μ_{12q}) and K̃=KF, both K̃/F and K̃/K are abelian. Abelian Artin/Hecke factorization and entireness of ζ_K̃/ζ_K transfer the common zero-free region from the Hecke factors over F to ζ_K, away from the pole at 1.

This is substantial infrastructure. The package does not claim that all needed number-field, Hecke-L-function, discriminant, and explicit-formula constructions already have matching Lean implementations.

## 3. Analytic interfaces

The implication theorem should take the following statements as explicit hypotheses. Pinned source locations and labels are in sources/source_manifest.json.

### A. Fixed controlled-predecessor reservoir

There exist absolute c₀>0 and x₀ such that for every x≥x₀, with

    L=log x, Y=exp(L^(1/10)), Z=exp(L^(3/10)),

at least c₀x/L² primes p∈(x,2x) satisfy

    p≡3 (mod 8), p-1=2rQ,
    r is a positive integer, Q is prime, Q>x^(9/10),
    every prime q dividing r satisfies Y<q<Z.

This is the fixed specialization (M,c,u)=(8,2,3) of R029 Proposition 2.1. Its modulus and constants do not vary with H.

### B. Common zero-free half-plane

For the single constant δ=10^-6, every cyclotomic field F containing μ_12 and every finite-order Hecke character η over F has L_F(s,η) zero-free for Re(s)>1-δ. The principal character's pole at 1 is allowed.

The common δ and universal field/character quantifiers are essential. A separate width depending on each field would not suffice.

### C. Uniform smooth prime-ideal estimate

Fix one nonnegative f∈C_c^∞((0,∞)) with f≥1 on [1,2]. There is C_f independent of K, its degree n, discriminant D, and x such that

    Θ_(K,f)(x) ≤ C_f [x+x^(1-δ)(log D+n)]

whenever x≥2 and ζ_K has the required zero-free region.

The fixed-base R029 Proposition 2.2 cannot replace this interface because its constant depends on the base. The algebraic layer and B–C instead produce an absolute C such that, for every H≥2, reduced u/v≠1 of height at most H, prime q>H, and x≥2,

    #Split_(u/v,q)(x,2x]
      ≤ C [x/(q(q-1)log x)
           + x^(1-δ)(1+2log q+q log H)/log x].

There must be no hidden u/v-dependent threshold.

### D. Optional progression interface

For each fixed k≥3 there exist C_k,c_k,ε_k>0 such that, for all N≥2,

    r_k(N) ≤ C_k N exp(-c_k(log N)^ε_k),

where r_k(N) is the largest size of a subset of [1,N] without a nonconstant k-term arithmetic progression. This is R159 Theorem 1.1, label ap:main. Constants and the eventual threshold may depend on k; no rate for k growing with x is supplied.

## 4. Counting and limiting layer

Take H=floor(sqrt(Y/L)). Establish H≥2 and H<Y<Z<x eventually. For the integer-only companion take A=floor(Y/L).

Formalize the bounds

    Σ_(prime q>Y) 1/(q(q-1)) ≤ C/(Y log Y),

    E_medium ≤ C H²x/(L Y log Y)
                 + C H²Z²x^(1-δ)log(2H)/L,

    E_large ≤ C H²x^(1/5)log H/L.

The large-factor product runs over 1≤b<a≤H and 1≤j≤floor(2x^(1/10)) with factors a^j-b^j. Every factor is a positive nonzero integer. Its logarithm bounds the number of distinct prime divisors exceeding x.

After division by x/L², bound the three terms by

    C/log Y,
    C exp(-δL+L^(1/10)+2L^(3/10))log(2H),
    C exp(-(4/5)L+L^(1/10))log H,

all tending to zero. Eventually their total is below c₀/2. The surviving prime count is at least (c₀/2)x/L² for the entire moving family.

Track floors, positivity, interval endpoints, and threshold changes explicitly. No threshold may silently depend on a moving rational.

### Short disjoint progressions with a primitive-root step

For each fixed target length k≥2, set ℓ=2k-1. Writing β_ℓ for the positive decay constant in interface D, use

    D_ℓ(x)=ceil(exp(((4/β_ℓ) log log x)^(1/ε_ℓ))).

Formalize the following additional finite and asymptotic steps, all of which are proved in the manuscript.

1. **Block packing.** Partition (x,2x)∩Z into at most x/D_ℓ+2 blocks, each with at most D_ℓ consecutive integers. Greedily remove nonconstant ℓ-term progressions in each block until its remainder is progression free. Translation and padding bound the total remainder by

       (x/D_ℓ+2) r_ℓ(D_ℓ) ≤ C_ℓ(x+2D_ℓ)/(log x)^4.

   Since D_ℓ=x^{o(1)}, this is eventually at most c x/(2(log x)²) when the initial good-prime set has size at least c x/(log x)². Hence at least c x/(2ℓ(log x)²) pairwise disjoint ℓ-term progressions were removed.

2. **Height comparison.** Prove D_ℓ=o(H) and D_ℓ=o(A), for A=floor(Y/L). The logarithm of D_ℓ is a fixed power of log log x, while log H is asymptotic to (log x)^(1/10)/2. This is for each fixed ℓ, with an ℓ-dependent eventual threshold.

3. **Constant step character.** In a progression p_i=p_0+i d_0 of at least two primes, all 3 modulo 8, with 0<d_0<min p_i, the Legendre symbol (d_0/p_i) is constant. For every odd prime λ dividing d_0, the residue p_i modulo λ is constant and nonzero, and quadratic reciprocity has a constant sign because all p_i are 3 modulo 4. The factor 2 has symbol -1 at every term.

4. **Choose the subprogression.** If the common step character is -1, retain the first k terms and keep d=d_0. If it is +1, retain indices 0,2,...,2k-2 and set d=2d_0. The identity (2/p_i)=-1 makes the retained step a nonresidue at every retained prime in both cases. Its diameter remains below D_ℓ, and 2≤d≤A eventually. The integer order theorem therefore makes d a primitive root modulo every term. Taking subsets preserves disjointness, so the progression count is unchanged.

5. **Reciprocal pair orders.** For distinct retained primes p_i,p_j, the signed difference p_j-p_i has absolute value between 8 and D_ℓ, and represents p_j modulo p_i. The signed-integer order theorem gives full or half order according to its Legendre symbol. Quadratic reciprocity gives (p_j/p_i)(p_i/p_j)=-1, so exactly one direction has full order and the other half order.

These deductions use interface D in addition to A–C. They establish a count of disjoint progressions of diameter exp(O_k((log log x)^{A_k})); they do not give a uniform rate when k grows with x.

## 5. Dependency graph

~~~mermaid
flowchart TD
    A["Fixed reservoir A"] --> U["Uniform exceptional-prime count"]
    B["Common zero-free region B"] --> S["Uniform Kummer splitting"]
    C["Smooth estimate C"] --> S
    K["Degree, discriminant and splitting algebra"] --> S
    S --> U
    E["Prime tail and product bounds"] --> U
    U --> O["Growing-family exact orders"]
    O --> P["Power-map trichotomy"]
    O --> G["Squared ratios generate QR group"]
    O --> PACK["Short disjoint progression packing"]
    D["Progression theorem D"] --> PACK
    PACK --> AP["Primitive-root step and reciprocal pair orders"]
    Q["Step character, doubling and quadratic reciprocity"] --> AP
    O --> AP
~~~

The Python certificates form a separate finite branch: primality and factorization → subgroup tests → exact orders → power-map conclusion. They supply no evidence for the analytic exceptional-prime count.

## 6. Acceptance criteria

- Compile the new finite lemmas in a pinned Lean/Mathlib environment.
- Replace an analytic hypothesis only when the imported formal theorem matches its quantifiers, normalizations, and hypotheses.
- List any remaining hypotheses and their provenance in the final implication theorem.
- Use actual dependency reporting to audit axioms and placeholders. Neither a theorem name nor successful typechecking alone proves that an analytic input was established.
- Report the finite certificates, the new implication, and any separately verified analytic input as distinct accomplishments.

