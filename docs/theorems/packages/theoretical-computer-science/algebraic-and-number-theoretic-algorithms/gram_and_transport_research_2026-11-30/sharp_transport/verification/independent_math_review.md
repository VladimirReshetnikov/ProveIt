# Independent review: truncated universal coupling

## Exact literature boundary

Cheuk Ting Li and Venkat Anantharam, *Pairwise Multi-marginal Optimal Transport and Embedding for Earth Mover's Distance*, arXiv:1908.01388v2 (20 October 2019), PDF dated 22 October 2019, https://arxiv.org/pdf/1908.01388.

Section 8, Definition 37, defines the truncated ratio as the expectation of the minimum of the cost ratio and the threshold. Proposition 38 gives a circle upper bound. The sentence immediately after it explicitly states that sublinear growth in the threshold is unknown for squared Euclidean distance on R^n, n >= 2.

The paper's Section 5.2 constructs a single family of random variables for all probability laws on a standard probability space. Equations (5.12)--(5.13) and the surrounding paragraphs establish the marginals. Equation (5.14), on printed page 35, gives a tail bound before the q-th-moment integration. This is the key existing input, and must be explicitly credited.

Exact-phrase web searches for "truncated pairwise", "truncated coupling ratio", and subsequent 2024--2026 solutions returned the original paper and summaries, but no later solution. This is a limited novelty check, not a priority certification.

## Extraction of a weak-L1 estimate from (5.14)

Write the paper's geometric scale parameter as a=log(2), to avoid conflating it with the truncation threshold. Set theta=0. With Psi satisfying the ball-difference hypothesis in Theorem 4, the existing construction obeys

P(d(X_mu,X_nu)>2*2^(-i))
 <= 2 sum_(j<=i) (1+1_(j<i)) E min(2 Psi 2^j d(X_tilde,Y_tilde),1)
 <= 12 Psi 2^i E d(X_tilde,Y_tilde).

The last sum is geometric: sum_(j<i)2^j=2^i. Taking an infimum over the comparison coupling gives the same bound with W1. If 2*2^(-i) <= r < 4*2^(-i), then 2^i < 4/r, so

P(d(X_mu,X_nu)>r) <= min(1,48 Psi W1(mu,nu)/r).

For Euclidean R^d, Lebesgue measure satisfies the ball-difference hypothesis with Psi=vol(B^(d-1))/vol(B^d): slice two translated equal-radius balls in the translation direction; the lost length of each interval is at most the translation distance. Integrate over the (d-1)-dimensional transverse unit ball. A looser Psi=sqrt(d), if verified separately, is sufficient; no optimized constant is needed.

The input applies to all probability measures, not just individually finite-moment measures. For the truncated theorem it suffices that the pairwise transport cost Wp is finite. In that case W1 <= Wp by Holder applied to a comparison coupling, even when individual p-th moments relative to the origin are infinite.

## Upper bound for all p>1

Let C_d=48 Psi, w=Wp(mu,nu)>0, and T>0. Layer cake and W1<=Wp give

E min((d(X_mu,X_nu)/w)^p,T)
 = integral_0^T P(d(X_mu,X_nu)>w t^(1/p)) dt
 <= integral_0^T min(1,C_d t^(-1/p)) dt
 <= [p/(p-1)] C_d T^(1-1/p).

The trivial bound T also applies. Coincident laws are represented by the same random variable. Under the original convention 0/0=1, they contribute min(1,T), consistent with the bound since C_d>=1.

## Lower bound: finite antipodal cycle

For d>=2 embed the unit circle in R^d. Fix m>=2 and let x_i=(cos(pi*i/m),sin(pi*i/m)) for i=0,...,m. Put mu_i=(delta_(x_i)+delta_(-x_i))/2. The measures mu_0,...,mu_(m-1) are distinct, whereas mu_m=mu_0. For ANY coupling of the distinct measures, define X_m=X_0 and signs sigma_i by X_i=sigma_i*x_i. Then sigma_m=-sigma_0, so at least one adjacent sign change occurs on every sample outcome. Hence some i has P(sigma_(i+1)!=sigma_i)>=1/m.

For adjacent measures,

Wp(mu_i,mu_(i+1))=2 sin(pi/(2m)),

for every p>0: the two possible assignments have distances 2 sin(pi/(2m)) and 2 cos(pi/(2m)), respectively, and m>=2. On a sign change, the normalized p-th cost is cot(pi/(2m))^p.

For T>=1 choose m=ceil(pi*T^(1/p)). Then pi/(2m)<=1/2 and tan(t)<=2t on [0,1/2], so cot(pi/(2m))>=m/pi>=T^(1/p). Consequently

sup_(mu,nu) E min(cost_ratio,T) >= T/m >= T^(1-1/p)/(pi+1).

Together with the upper bound this proves Theta_(d,p)(T^(1-1/p)) for every fixed d>=2, p>1. For p=2 the order is sqrt(T). For 0<=T<=1, the exact universal ratio equals T because Dirac pairs always have cost ratio exactly one.

## Assessment

The upper-bound mechanism and finite-cycle obstruction are closely related to prior work and must not be presented as wholly new machinery. The specific sharp truncated growth law answers the question explicitly printed in Section 8, assuming no later resolution is found. A noteworthy caveat: mere sublinearity already follows from that paper's snowflake theorem by min(z^p,T)<=T^(1-q/p) z^q for any 0<q<1. Thus the paper's open-question sentence appears to overlook a simple consequence of its own results. The sharp exponent at q=1 is a stronger endpoint consequence of the tail estimate, but claims of a major breakthrough should be measured.

The proof does not need the correctness of the new repository theorems; the relation to OpenAI's optimal one-third Brenier regularity is a motivating comparison between a canonical optimal map and an arbitrary common-randomness section. Make this logical distinction explicit.
