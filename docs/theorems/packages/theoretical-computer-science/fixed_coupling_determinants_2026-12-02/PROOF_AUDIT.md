# Proof audit

## Unconditional mathematical steps (apart from classical #P-hardness)

1. **Positive matrices and fixed update amplitudes.** Centering an independent fair sign using base `I - (2/q) sum U_e` gives two positive multipliers. Each vertex receives at most three signed deviations of magnitude `1/q`; q>=12 ensures the base and every sample are positive definite. The graph, not a large numerical input, encodes the instance.
2. **Expectation identity.** Independence kills each term in the diagonal product having any sign used once. Every surviving sign is used twice and selected edges are disjoint. The same reasoning works with independent amplitude variables on one endpoint.
3. **Boundary table.** For odd L>=3, the two endpoint states have weights `P_(L-1), t P_(L-2), t P_(L-2), t^2 P_(L-3)`. Subtracting the product part leaves `t^L/A^2` in the (1,1) entry; the positive sign uses odd L. Dangling paths normalize all original vertex degrees to three. The matching constraint is local; expansion by the correlated term is exact.
4. **Integer radix.** Because L is odd, both terms in R have denominators dividing q^(L-1), and the effective activity is exactly `1/[q^2(q^(L-1)R)^2]`. No approximation or rounding is used in deriving the identity. B dominates every coefficient, so the full matching profile is a legitimate base-B digit string.
5. **Degree reduction.** Each vertex gadget has one more port than internal even positions. The unique remaining port must be matched externally; removing it leaves two even paths. This proves a bijection, not just a count inequality. A binary permanent with an isolated vertex is handled directly (or with a dummy query).
6. **Size and girth.** L is polynomial in v for fixed k. Every expanded cycle projects to a cycle of the old graph, and bipartiteness is preserved by odd subdivisions. The dangling arms do not create cycles. The family can be recognized by tracing degree-two chains from degree-three old vertices. Complexity estimates use an explicit adjacency-list encoding.
7. **Precision.** F/C=Z lies in [1,2). The prefactor alone has relative error <=e/B. At precision 1/(8 B^r) the scaled noisy observation is within 1/4 of the exact scaled value, whose omitted tail is less than 1/8. The nearest integer is therefore exactly the prefix. This proves sufficiency, not necessity, of O(N) accuracy bits for the reduction.
8. **Output size.** q^N F is an integer weighted matching count; each unmatched vertex contributes q choices. All intermediate numbers in the reduction have polynomial bit length, and the result itself has O_q(N) bits.

## Conditional results

- **Circuit lower bounds:** assume the web catalog family 379.3 sparse-support corollary in characteristic zero. Use the weighted version with one free amplitude per edge, not the fixed discrete-input graph. Odd subdivisions lift perfect matchings uniquely and even dangling paths never consume an original endpoint in a perfect matching. Homogeneous extraction and restriction cost only polynomial overhead and preserve Zariski-closure limits after the indicated coefficient projection. Truncated rational series at a regular interior point remove divisions at polynomial overhead. These are arithmetic, not Boolean-time lower bounds.
- **Exact upper bound:** assume AF-E01 in the catalog. Matching incidence clauses and a balanced adder circuit have O(v) size, with uniquely determined auxiliary variables. Query each cardinality, then use the radix identity. Encoding and machine simulations contribute polynomial overhead or constant factors in the exponent. The bound is not claimed optimal.

## Limitations

- The input support varies; the original paper's dense asymmetric template with a compulsory nonzero update at every potential edge is not maintained. The fixed-amplitude result can be expressed with binary support flags (both entries zero for absence).
- The almost-linear girth and precision exponents are for each fixed k (or fixed positive exponent slack), not a uniform linear-girth hardness result.
- The exponentially accurate polynomial-time approximation is on the recognizable padded promise family, not all subcubic graphs.
- Single-query metric reduction is from the binary permanent; the classical #P-completeness statement uses Turing reductions. No parsimonious reduction from arbitrary #P functions is asserted.
- No formal Lean verification or exhaustive literature priority review. The finite verification script uses independent exact reference computations, not an oracle for the imported results.
