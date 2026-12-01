# Exponential random-walk series: rigorous weak-noise limit

Research notes for the root agent, 2026-12-01. These are supporting lemmas,
not a separate user-facing deliverable.

## 1. Setup and theorem

Let `xi_j` be independent identically distributed real random variables with
`E xi=0`, `E xi^2=1`, and `|xi| <= L` almost surely. Fix `alpha>0`, `sigma>0`.
For `epsilon>0`, put `h=epsilon^2` and

\[
 S_{\epsilon,j}=\alpha h j+\sigma\epsilon\sum_{i=1}^j\xi_i,
 \qquad S_{\epsilon,0}=0,
 \qquad J_\epsilon=h\sum_{j=1}^{\infty}e^{-2S_{\epsilon,j}}.
\]

Then `J_epsilon` is finite almost surely. As `epsilon -> 0`,

\[
 J_\epsilon\Rightarrow
 J=\int_0^\infty e^{-2\alpha t-2\sigma B_t}\,dt
 \overset d=\frac{1}{2\sigma^2 G_\theta},
 \qquad \theta=\frac{\alpha}{\sigma^2},
\]

where `G_theta` is Gamma with shape `theta` and rate one. Every negative
moment converges:

\[
 \lim_{\epsilon\downarrow0}\mathbb E J_\epsilon^{-r}
 =(2\sigma^2)^r\frac{\Gamma(\theta+r)}{\Gamma(\theta)},
 \qquad r>0.
\]

Every positive moment of order `p<theta` also converges:

\[
 \lim_{\epsilon\downarrow0}\mathbb E J_\epsilon^p
 =(2\sigma^2)^{-p}\frac{\Gamma(\theta-p)}{\Gamma(\theta)}.
\]

For `p>=theta`, `liminf E J_epsilon^p = infinity` by weak convergence and
truncation, even in parameter cases where each fixed-epsilon moment is finite.

## 2. Finite time convergence

The strong law gives `S_epsilon,j/j -> alpha h>0`, proving almost-sure
convergence of the defining series for each epsilon. Donsker's invariance
principle, with linear interpolation, gives on every finite interval

\[
 S_\epsilon(t):=S_{\epsilon,\lfloor t/h\rfloor}
 \Rightarrow \alpha t+\sigma B_t.
\]

The step/interpolation discrepancy is at most
`alpha h+sigma epsilon L`, so is uniformly negligible. The integral map is
continuous for uniform convergence on compact intervals. Hence the finite
partial sum `h sum_{1<=j<=T/h} exp(-2S_epsilon,j)` converges in distribution to
the integral over `[0,T]`. End-point terms vanish in probability.

## 3. Uniform maximal estimate

Write `W_j=sum_{i<=j}xi_i`. Hoeffding's lemma gives

\[
 \mathbb E e^{u\xi}\le e^{u^2L^2/2}.
\]

For `n=ceil(1/h)`, therefore, `1<=nh<=2` when `h<=1`. Apply the
nonnegative-submartingale maximal inequality to
`exp(u sigma epsilon W_j)`, and then optimize `u`; apply the same argument
to `-W`. This yields

\[
 \mathbb P\!\left\{
 \sigma\epsilon\max_{j\le n}|W_j|\ge x\right\}
 \le 2\exp\left(-\frac{x^2}{2\sigma^2L^2nh}\right)
 \le 2\exp\left(-\frac{x^2}{4\sigma^2L^2}\right).
\]

In particular, for every fixed `c>0`,

\[
 \sup_{0<\epsilon\le1}
 \mathbb E\exp\left(c\sigma\epsilon\max_{j\le n}|W_j|\right)<\infty.
\]

This is the only maximal estimate needed. It is derived here, so no
special maximal version of Hoeffding needs to be imported.

## 4. Infinite tail tightness without a first-moment assumption

Choose `0<p<min(1,theta)`. Since xi is bounded,

\[
 \log\mathbb E e^{-2p(\alpha h+\sigma\epsilon\xi)}
 =(-2p\alpha+2p^2\sigma^2)h+O(\epsilon^3).
\]

Thus for sufficiently small epsilon this is at most `-c h`, for a fixed
`c>0`. Divide the sum into blocks of `n=ceil(1/h)` terms:

\[
 J_{\epsilon,k}=h\sum_{j=kn+1}^{(k+1)n}e^{-2S_{\epsilon,j}}.
\]

Using independent future increments and the maximal bound,

\[
 J_{\epsilon,k}
 \le hn\,e^{-2S_{\epsilon,kn}}
 \exp\left(2\sigma\epsilon
 \max_{\ell\le n}\left|\sum_{i=kn+1}^{kn+\ell}\xi_i\right|\right),
 \qquad
 \mathbb E J_{\epsilon,k}^p\le C e^{-ck}.
\]

The nonnegative drift inside the block only improves this upper bound.
Since `p<=1`,

\[
 \mathbb E\left(\sum_{k\ge K}J_{\epsilon,k}\right)^p
 \le C\sum_{k\ge K}e^{-ck}\le C'e^{-cK}.
\]

Markov's inequality gives uniform tail tightness. Combining it with
finite-time convergence proves `J_epsilon => J`.

**Why the fractional moment is necessary:** if `alpha<=sigma^2`, the
ordinary mean of the infinite Brownian integral is infinite, and the
corresponding discrete first-moment argument cannot work. The fractional
moment argument covers every `alpha>0`.

For positive moment convergence of any order `p<theta`, choose
`p<q<theta`. The same block computation gives
`E J_epsilon,k^q <= C exp(-ck)`. If `q<=1`, use subadditivity as above;
if `q>1`, use Minkowski in `L^q` and sum the geometric sequence of block
norms. This gives a uniform `q`-moment bound and hence uniform
integrability at order `p`.

## 5. All inverse moments are uniformly integrable

Keep the first n terms. Since `nh>=1`,

\[
 J_\epsilon\ge hn\,e^{-2\max_{1\le j\le n}S_{\epsilon,j}}
 \ge e^{-2\max_{1\le j\le n}S_{\epsilon,j}}.
\]

Also

\[
 \max_{j\le n}S_{\epsilon,j}
 \le 2\alpha+\sigma\epsilon\max_{j\le n}|W_j|.
\]

The maximal exponential bound implies
`sup_epsilon E J_epsilon^{-r}<infinity` for every `r>0`. Applying the
same estimate at `2r` proves uniform integrability of `J_epsilon^{-r}`.
Weak convergence and uniform integrability now prove convergence of
all inverse moments. This is a direct argument and does not rely on
exchange of an infinite-time limit with expectations.

## 6. Identification of the Brownian law

By Brownian scaling and symmetry,

\[
 J\overset d=\frac1{\sigma^2}
 \int_0^\infty e^{2B_u-2\theta u}\,du.
\]

Dufresne's identity says the last integral has law `(2G_theta)^(-1)`.
Theorem 6.2 of Matsumoto--Yor (2005), Part I, states precisely this
normalization and gives a proof. Gamma integration supplies all the
moment formulas above.

If a tree-information argument establishes, uniformly in the environment,

\[
 \frac{m_\epsilon}{\epsilon}
 =(1+o(1))(2\kappa J_\epsilon)^{-1/2},
\]

then

\[
 \left(\frac{m_\epsilon}{\epsilon}\right)^2
 \Rightarrow\frac{\sigma^2}{\kappa}G_\theta,
 \qquad
 \lim\mathbb E\left(\frac{m_\epsilon}{\epsilon}\right)^q
 =\left(\frac{\sigma^2}{\kappa}\right)^{q/2}
 \frac{\Gamma(\theta+q/2)}{\Gamma(\theta)}
 \quad(q>0).
\]

The gamma rate for the squared limiting information is therefore
`kappa/sigma^2`, not `2 kappa/sigma^2`.

## 7. Exact fixed-epsilon moment threshold

Put `T_epsilon=sum_{j>=0} exp(-2 S_epsilon,j)=1+J_epsilon/h` and
`A=exp[-2(alpha h+sigma epsilon xi)]`. Then

\[
 T_\epsilon\overset d=1+A T_\epsilon',
\]

where `T_epsilon'` is independent of A and has the same law. For every
`p>0`,

\[
 \mathbb E T_\epsilon^p<\infty
 \quad\Longleftrightarrow\quad \mathbb E A^p<1.
\]

Sufficiency: for `p<=1`, use `(sum a_j)^p<=sum a_j^p`; for `p>1`,
use Minkowski and `||prod_{i<=j}A_i||_p=(E A^p)^{j/p}`. Necessity:
assuming a finite moment, the strictly positive random difference
`(1+AT')^p-(AT')^p` has positive finite expectation. Hence

\[
 (1-\mathbb E A^p)\mathbb E T_\epsilon^p>0.
\]

This includes the equality case `E A^p=1`: the moment is infinite.

If weighted capacity gives `m_epsilon^{-2}` comparable to `T_epsilon`
with finite positive deterministic constants (constants may depend on
epsilon), then for every `r>0`,

\[
 \mathbb E m_\epsilon^{-r}<\infty
 \Longleftrightarrow
 \mathbb E e^{-r(\alpha\epsilon^2+\sigma\epsilon\xi)}<1
 \Longleftrightarrow
 \alpha\epsilon^2>\frac1r\log\mathbb E e^{-r\sigma\epsilon\xi}.
\]

For Rademacher noise this is

\[
 \alpha\epsilon^2>\frac1r\log\cosh(r\sigma\epsilon).
\]

The right side divided by epsilon squared tends to `r sigma^2/2`.
Do **not** substitute a non-strict limiting inequality for the exact
finite-epsilon criterion. At `alpha=r sigma^2/2`, Rademacher noise has
finite moments at every sufficiently small positive epsilon because
`log cosh x<x^2/2` for nonzero x, while the limiting gamma inverse
moment is infinite. The appropriately rescaled finite moments then
diverge as epsilon tends to zero.

For a fixed target success `s in (1/4,1)`, the root agent has proved
elementary bounds `c_s/m <= K_s <= C_s/m+1` for independent repeated
experiments with the same root. Therefore the same criterion governs
`E K_s^r`, providing an exact operational moment transition.

## 8. Orientation and order-of-limits cautions

For a conventional fixed root with root-to-leaf cumulative signal A,
the full-boundary finite-time weak-noise information is

\[
 R_A(t)=\left(2\kappa\int_0^t e^{-2A(s)}ds\right)^{-1/2}.
\]

It is pathwise decreasing. The stochastic logistic expression
`e^{A(t)}/sqrt(2 kappa integral_0^t e^{2A(s)}ds)` instead corresponds
to adding new roots recursively. For Brownian A with drift, these
processes agree at each fixed time in distribution by time reversal,
but they do not agree as stochastic processes. Do not identify their
pathwise behavior.

The infinite-series lemma proves the weak-noise limit after infinite
depth, once the exact tree-information normal-form reduction is proved.
Any statement about `alpha downarrow0` derived from the gamma law is an
additional limit taken **after epsilon downarrow0**. No uniform
double-scaling theorem in alpha has been proved here.

For example the gamma formula yields the iterated-limit onset

\[
 \mathbb E(m_\epsilon/\epsilon)
 \longrightarrow \frac{\sigma}{\sqrt\kappa}
 \frac{\Gamma(\theta+1/2)}{\Gamma(\theta)}
 \sim\frac{\sqrt\pi\,\alpha}{\sigma\sqrt\kappa}
 \quad(\alpha\downarrow0),
\]

as opposed to the homogeneous square-root amplitude. This is a useful
derived consequence, with the order of limits retained.

## 9. Verified primary references and novelty scope

* H. Matsumoto and M. Yor, *Exponential functionals of Brownian motion,
  I: Probability laws at fixed time*, Probability Surveys **2** (2005),
  312--347. Theorem 6.2 on printed p.334. DOI
  https://doi.org/10.1214/154957805100000159 ; author preprint
  https://arxiv.org/abs/math/0511517 ; inspected full text
  https://www.emis.de/ft/46813 . The cited theorem credits D. Dufresne,
  *The distribution of a perpetuity, with application to risk theory
  and pension funding*, Scandinavian Actuarial Journal (1990), 39--79.
* M. D. Donsker, *An invariance principle for certain probability limit
  theorems*, Memoirs AMS no.6 (1951), 1--12, in *Four Papers on
  Probability*. Verified publisher DOI https://doi.org/10.1090/memo/0006 .
* W. Hoeffding, *Probability inequalities for sums of bounded random
  variables*, Journal of the American Statistical Association **58**
  (301) (1963), 13--30. Verified publisher DOI
  https://doi.org/10.1080/01621459.1963.10500830 . A primary-paper mirror
  is https://www.cs.rpi.edu/academics/courses/spring06/random/hoefding.pdf .
* S. Pasquali, *The stochastic logistic equation: stationary solutions
  and their stability*, Rendiconti del Seminario Matematico della
  Universita di Padova **106** (2001), 165--183. Gamma stationary law
  appears in equation (22), printed p.174. Publisher/archive entry
  https://www.numdam.org/item/RSMUP_2001__106__165_0/ .

The Brownian integral identity, gamma stationary distribution, random
perpetuity moment condition, and invariance-principle machinery are
classical, not candidates for novelty. The candidate contribution is the
exact all-degree four-state posterior reduction, its weak-disorder
infinite-boundary gamma amplitude, the full Gaussian scale-mixture law,
and the operational repetition-cost transition. Targeted searches for
four-state/Potts reconstruction with random environment, weak disorder,
critical diffusion, Dufresne, and gamma law did not locate a matching
theorem. That bounded search does not certify priority or significance.
