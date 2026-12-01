# Independent mathematical review

Prepared November 30, 2026. This is a human-readable review and proof-obligation record. No new Lean proof was compiled during this work. The exact-arithmetic certificate in this directory proves only its explicitly listed rational inequalities.

## 1. Verified source boundary

The external mathematical input is the fixed-rate binary-channel contraction theorem in `openai/math`, commit `3344da59991ed94f9ba711217b29c1d760badfa6`.

- [Mathlib-only comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SoftChannel204.lean).
- [Proof module and public theorem wrappers](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/InformationTheory/SoftChannel/Main.lean).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SoftChannel204.json).
- [Scope guide](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/119.md).

The actual solution module proves `OAI.SoftChannel204.softContraction`, `softAttainment`, `softInformationIdentity`, `sharpProduction`, and `fullMain`. The comparator challenge ends with a placeholder proof because it is a statement-comparison target; it must not be imported as a proved dependency. The configuration permits `propext`, `Quot.sound`, and `Classical.choice`, and has `enable_nanoda: false`. Inspection is not a fresh Lean build or an independent-kernel replay. The repository toolchain is Lean 4.34.1.

The source's fixed-rate contraction allows arbitrary mean. The zero-mean condition is imposed by the new convex-mixture transfer, where information is exactly the average of the scalar entropy deficit. The new results do not strengthen the source for fixed independent noise; they extend its sharp curve to a specified family of correlated-noise channels.

Throughout, logarithms are natural, the cube average is a probability average, and the number operator satisfies N chi_S = |S| chi_S. The factor 1/2 in the coordinate-flip definition of N is essential.

## 2. Convex entropy radius: sign and boundary audit

Let psi(r) = ((1+r) log(1+r) + (1-r) log(1-r))/2, with the continuous endpoint convention, and let R(u) = psi^{-1}(E psi(u)), where the inverse has range [0,1]. This is defined for every vector with entries in [-1,1], without a mean restriction.

For t = psi(r), 0 < r < 1, define K(t) = (1-r^2) atanh(r)^2. Direct differentiation gives

    K'(t) = 2(1-r atanh r),
    K''(t) = -2 - 2r/((1-r^2) atanh r) < 0.

Moreover, K''(t) <= -4, since atanh r <= r/(1-r^2). Both endpoint values of K are zero. Weighted Cauchy-Schwarz followed by concavity of K proves the positive semidefiniteness of the Hessian of R on the positive open orthant. Continuity gives the closed positive orthant. Coordinate monotonicity and

    |theta u + (1-theta)v| <= theta |u| + (1-theta)|v|

extend convexity to all signs. This route handles u = 0, where R need not be differentiable. A Hessian computation alone on the complement of zero would leave a genuine gap; the positive-orthant extension supplies it.

For any probability measure mu on [0,1], the map r -> T_r u is continuous into a finite-dimensional compact cube. Jensen therefore applies to its ordinary coordinatewise integral, not merely to finitely supported measures.

## 3. Exact equality for fixed independent noise

Assume n >= 1, E u = 0, |u| <= 1, and 0 < rho_0 < 1. Suppose R(T_{rho_0}u) = rho_0 R(u).

If u = 0 there is nothing to prove. Otherwise put a = R(u) > 0. For rho_0 <= q <= 1, the semigroup property and the imported contraction give

    rho_0 a = R(T_{rho_0/q} T_q u)
             <= (rho_0/q) R(T_q u)
             <= rho_0 a.

Thus E psi(T_q u) = psi(q a) on a nonempty interval inside (0,1). For every 0 < q < 1 the noise kernel has strictly positive entries. A nonconstant u therefore has |T_q u(x)| < 1 at every x. Consequently both sides are real analytic in q on the connected interval (0,1), and equality extends to that entire interval.

In the Walsh expansion, T_q u = q u_1 + O(q^2), because the constant coefficient is zero. Comparing the quadratic terms as q decreases to zero gives a^2 = E u_1^2 = W_1(u).

The scalar function f(s) = psi(sqrt(s)) is strictly convex on [0,1]: its power series is sum_{j>=1} s^j/(2j(2j-1)), with a positive s^2 coefficient. Hence

    R(u)^2 >= E u^2 >= W_1(u).

Equality in the first inequality forces u^2 constant; equality in the second forces u to have only first-level Walsh coefficients. Write u = sum_i a_i chi_i. The second-level coefficient of u^2 at {i,j} is 2 a_i a_j. Constancy of u^2 implies that at most one a_i is nonzero. Thus u = a_i chi_i: a signed soft coordinate. Conversely every such u attains equality.

This proof does not infer uniqueness from the source's attainment statement. It proves the required rigidity separately. At rho = 0 and rho = 1, every balanced u attains equality, so those endpoints must be excluded from the fixed-rate uniqueness claim.

## 4. Complete equality classification for mixtures

Write q = integral r mu(dr). The proof chain is

    R(T_mu u) <= integral R(T_r u) mu(dr) <= q R(u).

- If mu((0,1)) > 0, equality implies equality in the second inequality for almost every interior r. The fixed-rate rigidity above then forces u = 0 or a signed soft coordinate. These functions attain equality.
- If mu is supported on {0,1} and 0 < q < 1, T_mu u = q u for balanced u. Equality holds exactly when |u| is constant. Thus every balanced Boolean function, multiplied by a scalar in [0,1], is an equality case, regardless of its Fourier degree.
- If q = 0 or q = 1, the channel is respectively complete refresh or the identity, and every balanced u is an equality case.

For the second bullet, if |u| is nonconstant, strict concavity of K in the Hessian proof gives strict positivity of d^2 R(tu)/dt^2 for 0 < t < 1. Thus R(qu) < q R(u). If |u| is constant, R(tu) = t R(u) for t >= 0. This also proves the endpoint classification for soft, not only Boolean, functions.

## 5. Nonlocal entropy production and semigroup audit

Let b >= 0 and let nu be a positive measure on [0,1), possibly of infinite mass, such that integral (1-r) nu(dr) < infinity. Set

    L = b N + integral (Id-T_r) nu(dr),
    lambda = b + integral (1-r) nu(dr).

In a fixed cube dimension the operator integral exists: on Walsh degree k, 0 <= 1-r^k <= k(1-r). Equivalently, all its matrix entries are absolutely integrable after the cancellation in Id-T_r. L is a positive Markov generator, with Fourier eigenvalues b k + integral (1-r^k) nu(dr), and e^{-tL} preserves the mean and the interval [-1,1].

For a nonzero balanced interior u, a = R(u) lies in (0,1), and

    DR(u)[v] = E[atanh(u) v]/atanh(a).

The supporting-hyperplane inequality has the following direction:

    R(T_r u) >= R(u) + DR(u)[T_r u-u].

Together with fixed-rate contraction this gives

    E[atanh(u)(u-T_r u)] >= (1-r) a atanh(a).

There are two valid routes for the local term: use the source's `sharpProduction` theorem at mean zero, or divide the preceding inequality by 1-r and let r increase to 1. With the stated normalization, (Id-T_r)/(1-r) tends to N. Integrating yields

    E[atanh(u) L u] >= lambda a atanh(a).

No derivative of a measure or interchange with an infinite scalar quantity is needed. For interior u, atanh(u) is bounded, and finite dimensionality plus the integrability assumption justifies the operator integral.

Along v_t = e^{-tL}u, differentiating gives d R(v_t)/dt = -E[atanh(v_t)L v_t]/atanh(R(v_t)) <= -lambda R(v_t). A nonzero initial u stays nonzero at finite times because e^{-tL} is an invertible finite matrix. The zero input is treated separately. Gronwall gives

    E psi(e^{-tL}u) <= psi(e^{-lambda t} R(u)).

First prove this for interior inputs. For |u| <= 1, apply it to (1-epsilon)u and let epsilon decrease to zero. This avoids undefined endpoint products involving atanh(1). Do not state a finite-valued boundary entropy-production inequality without a separate extended-real convention.

Every soft coordinate satisfies L u = lambda u and attains both bounds. If nu((0,1)) > 0, equality in the interior production inequality forces a soft coordinate or zero, since a zero integral of its nonnegative defect forces equality at an interior r and the fixed-rate rigidity applies. No proof of uniqueness for pure-N entropy production is asserted here: equality of the derivative at a single time would not by itself imply equality of the semigroup profile.

## 6. Fractional number operators

For 0 < alpha < 1, scaling and integration by parts yield

    k^alpha = alpha/Gamma(1-alpha) * integral_0^infinity
              (1-exp(-k s)) s^(-1-alpha) ds.

Thus N^alpha is an admissible L with b = 0 and

    nu(dr) = alpha/Gamma(1-alpha) * dr/[r (-log r)^(1+alpha)],  0 < r < 1.

The first eigenvalue is lambda = 1, so the sharp information profile is psi(e^{-t}R(u)), for every alpha in (0,1]. The alpha = 1 case is N itself. The alpha = 0 limiting operator Id-T_0 has extra constant-modulus equality cases and must not be included in an interior-jump rigidity statement.

## 7. The balanced condition is necessary for the transfer

For mean m, true binary information is I_m(u) = E psi(u)-psi(m). Define the tempting extension R_m(u) = psi^{-1}(I_m(u)). This functional is not generally convex on the fixed-mean hyperplane, and the mean-correlation mixture profile for it is false.

Here is an analytic counterexample to the profile. Let f be a nonconstant Boolean function with mean 0 < |m| < 1, and take mu_q = (1-q) delta_0 + q delta_1. Then T_{mu_q} f = m+q(f-m), and

    I_m(T_{mu_q} f) = q^2/2 + O(q^3)

as q decreases to zero, because Var(f) = 1-m^2 and psi''(m) = 1/(1-m^2). Initially I_m(f) = log 2-psi(m). Put r_m = psi^{-1}(I_m(f)); then 0 < r_m < 1. The proposed bound would have right side

    psi(q r_m) = q^2 r_m^2/2 + O(q^4),

which is strictly smaller for all sufficiently small q > 0. The four-point Boolean function (1,1,1,-1) has m = 1/2 and supplies a concrete cube example.

Failure persists arbitrarily near a constant soft channel. On four equiprobable atoms, let v = (1,1,1,-3) and u_epsilon = 1/2 + epsilon v. Then

    I_{1/2}(u_epsilon) = 2 epsilon^2 - (16/9)epsilon^3 + O(epsilon^4),
    R_{1/2}(u_epsilon) = 2 epsilon - (8/9)epsilon^2 + O(epsilon^3).

Consequently R_{1/2}(u_{a epsilon}) > a R_{1/2}(u_epsilon) for 0 < a < 1 and sufficiently small epsilon > 0. `audit_certificates.py` gives an independent exact rational-series certificate at epsilon = 1/100 and a = 1/2. It certifies a radius defect greater than 21/1,000,000; no floating-point assertion is used for that certificate.

## 8. Optional quantitative radial estimate

For every nonzero u with |u| <= 1 and 0 < a < 1,

    a R(u)-R(a u) >= a(1-a) Var(u^2)/(256 R(u)).

This elementary estimate gives a quantitative version of the endpoint-mixture equality classification. It does not, by itself, give closeness to a dictator for an arbitrary mixture.

Proof. The statement does not require balance: it holds for every nonzero signed vector u in the closed cube, with arbitrary positive probability weights. Put f(t)=R(tu), M=R(u)>0, and V=Var(u^2). First take max |u| < 1; boundary vectors follow by applying the result to c*u and letting c increase to one. At t = 0 the ray has the expansion f(t)=t*sqrt(E u^2)+O(t^3), so the one-sided derivatives required below exist. For 0 < t <= 1, set A(t)=E psi(tu) and B(t)=A''(t)=E[u^2/(1-t^2u^2)]. Strong concavity K'' <= -4 means K(s)+2s^2 is concave, hence

    E K(psi(tu)) <= K(A(t))-2 Var(psi(tu)).

Weighted Cauchy-Schwarz gives A'(t)^2 <= B(t) E K(psi(tu)). Differentiating psi(f(t))=A(t) therefore gives

    f''(t) >= 2 E[u^2/(1-t^2u^2)] Var(psi(tu))
                 /[(1-f(t)^2)atanh(f(t))^3].

For 0 < t <= 1/2, the function x -> psi(t*sqrt(x)) on [0,1] has derivative at least t^2/2, including its continuous derivative at zero. The independent-copy identity for variance then proves Var(psi(tu)) >= t^4 V/4. Convexity gives f(t) <= t M <= 1/2, so atanh(f(t)) <= 4f(t)/3. Finally psi(r) >= r^2/2 and psi(r) <= r^2 for |r| <= 1 give E u^2 >= M^2/2. Inserting these bounds yields

    f''(t) >= (27/256) t V/M,  0 < t <= 1/2.

The exact Green kernel for a f(1)-f(a), using f(0)=0, is G_a(t)=(1-a)t for t <= a and G_a(t)=a(1-t) for t >= a. On [0,1/2] it is at least a(1-a)t; outside that interval f'' is nonnegative. Integration therefore gives

    a f(1)-f(a) >= (27/256) a(1-a) V/M * integral_0^(1/2) t^2 dt
                 = (27/6144) a(1-a) V/M
                 >= a(1-a) V/(256 M).

For a boundary vector replace u by c*u, 0<c<1. Then R(cu) tends to M>0 and Var((cu)^2)=c^4 V, so continuity proves the closed-cube statement. The proof also works on weighted finite spaces without any dimension-dependent constant. It establishes closeness of the squared amplitudes to a constant under a small radial deficit, not closeness to a coordinate.

## 9. Claims that the argument does not establish

- General exchangeable noise is not necessarily a nonnegative mixture of independent noise with a common correlation in [0,1]. The theorem concerns precisely the stated mixture family.
- Negative correlations need separate treatment. Replacing the first moment by the absolute first moment in the positive-mixture proof is not justified.
- A latent correlation revealed to the receiver is a different channel; its information is an average of fixed-rate informations, not the information of the averaged posterior.
- No dimension-free quantitative distance-to-dictator theorem has been proved here from a small general-mixture defect.
- No current-session Lean validation or independent-kernel validation of the new statements is claimed.
- The derived theorem is a fully proved consequence of the imported mathematical result, but a limited literature search cannot establish priority or the significance of a breakthrough claim.
