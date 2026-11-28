# A finite Taylor polynomial replaces the adaptive cutoff's Gamma argument

## Status, baseline, and precise new claim

The live proposal corpus at ProveIt commit `e091e5131af582af7dcc6f0ed4c9367f0569c6cc` already includes `docs/proposals/grh_adaptive_far_cutoff/report.tex`. Its signed remote remainder, order of arithmetic choices, and local analyticity input are therefore **assumed implemented**. They are not new recommendations here.

The additional simplification is confined to the analytic selection theorem and its interface. Use a positive finite sum of ordinary exponentials, with a fixed integer degree and a rate tending to zero, on the polynomially wide window `[A,A^2]`. A finite Taylor remainder at zero bounds the average. Its elementary cumulative distribution function controls both tails. This removes the adaptive proposal's increasing derivative order, Cauchy derivative bound, differentiation under the Laplace integral, Gamma moments, and exponential-moment concentration estimates. The substitute needs only ordinary real Laplace values and one fixed finite Taylor polynomial. It does not require a complex analytic continuation of the actual Laplace integral.

The existing real-sample Landau proposal already uses the algebraic binomial kernel for positivity of coefficients. We credit that fact: the new claim is the finite-jet sufficient contract and its use as a localized signed cutoff selector, with a polynomially wide window that the arithmetic constructor permits. Neither the kernel itself nor elementary finite differences are claimed as a new general mathematical invention.

This is a complete paper proof and source integration plan. No Lean implementation or project rebuild is claimed.

## 1. The finite-jet selection theorem

Let `N>=2` be a fixed integer. Let `f_0,f_1:[0,infinity)->R` be continuous and suppose

\[
|f_j(v)|\le C(1+v)\qquad(v\ge0,\ j=0,1),
\]

where `C>=0`. Their ordinary real Laplace transforms exist for every real `s>0`:

\[
F_j(s)=\int_0^\infty f_j(v)e^{-sv}\,dv.
\]

Assume there are complex polynomials `P_0,P_1` of degree at most `N-2`, numbers `r>0` and `M>=0`, such that

\[
|F_j(s)-P_j(s)|\le M s^{N-1}\qquad(0<s\le r).
\tag{1}
\]

This is a finite Taylor approximation along the positive real axis. No hypotheses about complex values of the actual integral are part of the theorem.

Put

\[
D_N=N^N2^{N-1}.
\]

For all sufficiently large `A`, uniformly for every `c>=0`, some `W in [A,A^2]` satisfies

\[
\begin{split}
f_0(W)-c f_1(W)\le(1+c)\bigl[&2D_NM A^{-3N/2}
   +4C A^{1-N/2}\\
   &+6CN A^2e^{-\sqrt A}\bigr].
\end{split}
\tag{2}
\]

One sufficient threshold is any `A` satisfying

\[
A\ge4,\qquad \sqrt A\ge\log(4N),\qquad N A^{-3/2}\le r.
\tag{3}
\]

It depends on the two fixed functions and `N`, and is independent of `c`.

### 1.1 A positive kernel with an explicit cumulative distribution

For `t>0` set

\[
p_{N,t}(v)=Nt e^{-tv}(1-e^{-tv})^{N-1}\qquad(v\ge0).
\tag{4}
\]

It is nonnegative. Direct differentiation gives

\[
\int_0^v p_{N,t}(u)\,du=(1-e^{-tv})^N,
\qquad \int_0^\infty p_{N,t}(u)\,du=1.
\tag{5}
\]

Thus its cumulative distribution is an elementary power. No moment formula or probability limit theorem is needed.

### 1.2 Its average is a finite difference of ordinary Laplace values

The binomial theorem gives

\[
p_{N,t}(v)=Nt\sum_{j=0}^{N-1}(-1)^j\binom{N-1}{j}e^{-(j+1)tv}.
\tag{6}
\]

Every summand multiplied by `f` is absolutely integrable, by the linear growth assumption. Therefore

\[
\int_0^\infty f(v)p_{N,t}(v)\,dv
=Nt\sum_{j=0}^{N-1}(-1)^j\binom{N-1}{j}F((j+1)t).
\tag{7}
\]

For every polynomial `P` of degree at most `N-2`,

\[
\sum_{j=0}^{N-1}(-1)^j\binom{N-1}{j}P((j+1)t)=0.
\tag{8}
\]

This is the `(N-1)`st forward difference of `P`, up to sign; each forward difference reduces the degree. Equivalently, it follows by induction on monomial degree and Pascal's identity.

If `Nt<=r`, subtract `P` in (7), use (1), and bound `j+1<=N`. Then

\[
\begin{split}
\left|\int f p_{N,t}\right|
&\le Nt\sum_{j=0}^{N-1}\binom{N-1}{j} M((j+1)t)^{N-1}\\
&\le N M t^N\,2^{N-1}N^{N-1}
=D_N M t^N.
\end{split}
\tag{9}
\]

Only `N` ordinary positive-real samples of `F` appear. The integer `N` stays fixed as the cutoff tends to infinity.

### 1.3 Elementary estimates outside the wide window

Set `t=A^{-3/2}` and `I=[A,A^2]`. Since `1-e^{-u}<=u` for `u>=0`, (5) gives

\[
\int_0^A p_{N,t}(v)\,dv\le(tA)^N=A^{-N/2}.
\tag{10}
\]

For `A>=1`, its weighted lower tail satisfies

\[
\int_0^A(1+v)p_{N,t}(v)\,dv
\le(1+A)A^{-N/2}\le2A^{1-N/2}.
\tag{11}
\]

For the upper tail use simply `p_{N,t}(v)<=Nt e^{-tv}`. Elementary integration yields

\[
\int_{A^2}^{\infty}p_{N,t}(v)\,dv\le Ne^{-\sqrt A},
\tag{12}
\]

and

\[
\begin{split}
\int_{A^2}^{\infty}(1+v)p_{N,t}(v)\,dv
&\le N(1+A^2+t^{-1})e^{-tA^2}\\
&\le3NA^2e^{-\sqrt A}.
\end{split}
\tag{13}
\]

The last inequality uses `t^-1=A^(3/2)<=A^2` and `1<=A^2`. In particular,

\[
\mu_I:=\int_Ip_{N,t}\ge1-A^{-N/2}-Ne^{-\sqrt A}\ge\tfrac12
\tag{14}
\]

under (3): because `N>=2`, the first omitted term is at most `1/4`; the second is at most `1/4` by the logarithmic threshold.

### 1.4 Select a favorable point

For `f=f_0-cf_1`, the growth constant is at most `C(1+c)`. Its approximating polynomial is `P_0-cP_1` and the Taylor remainder constant is at most `M(1+c)`. The same kernel and threshold work for every `c`.

The integral over `I` is bounded above by the absolute full average plus the integral of `|f|` outside `I`. Equations (9), (11), and (13) therefore give

\[
\int_I f p_{N,t}\le(1+c)
 \bigl[D_NM A^{-3N/2}+2CA^{1-N/2}+3CNA^2e^{-\sqrt A}\bigr].
\]

Continuity gives a minimum of `f` on the compact interval `I`. That minimum is at most the displayed integral divided by `mu_I`. Using (14) proves (2). This completes the theorem.

## 2. How a local closed formula supplies the finite jet

If a closed expression `mathcal F(z)` is holomorphic near zero and agrees with the ordinary real Laplace transform for small positive real `z=s`, then (1) follows for every fixed `N`.

No Cauchy coefficient estimate is needed. Divide successively by `z` after subtracting the value at zero, with the removable values filled in. After `N-1` steps,

\[
\mathcal F(z)=a_0+a_1z+\cdots+a_{N-2}z^{N-2}
                  +z^{N-1}H(z),
\tag{15}
\]

where `H` is holomorphic near zero. Continuity bounds `H` on a sufficiently small real interval. This supplies `P` and `M` in (1). Equivalently, use the finite tail of the convergent power series of `mathcal F`. The coefficients and bound are allowed to depend on fixed `N`.

This is strictly less input than controlling derivatives whose order grows with the cutoff. More generally the selector works whenever the real transform has the stated finite Taylor approximation, even if no complex continuation of the actual integral has been supplied.

## 3. The real Laplace identity for the prime remainder

For fixed admissible `P=(Q,d)`, let `q` be either `1` or `Q`, and retain the source's notation

\[
R_q(y)=\sum_{1\le n\le y}\lambda_q(n)(1/n-1/y)
              -\frac{\log y}{\varphi(q)}-c_q,
\qquad f_q(v)=R_q(e^v).
\]

Here `lambda_q(n)>=0`, and `c_q=G_q(1)` is real, with `G_q=logDerivMean d q`. The source already proves the algebraic normalization, reality, and local holomorphy of `G_q` at `1`.

For every real `s>0`, the actual real Laplace transform equals

\[
F_q(s)=\frac{G_q(1+s)/(1+s)-c_q}{s}.
\tag{16}
\]

This can be proved directly over real `s>0`; an identity theorem for a complex Laplace integral is unnecessary.

Indeed, write the nonnegative finite-sum part as

\[
\sum_{n\ge1}\lambda_q(n)(1/n-e^{-v})_+.
\]

Tonelli's theorem allows termwise integration. For `n>=1`, elementary integration gives

\[
\int_0^\infty(1/n-e^{-v})_+e^{-sv}\,dv
 =\frac{n^{-1-s}}{s(s+1)}.
\tag{17}
\]

The source's Dirichlet-series identity, valid for `Re u>1`, specializes at `u=1+s` to

\[
\sum_{n\ge1}\lambda_q(n)n^{-1-s}
       =\frac{1+s}{\varphi(q)s}+G_q(1+s).
\tag{18}
\]

Absolute convergence also follows from `lambda_q(n)<=2 Lambda(n)` and the standard von Mangoldt series in this half-plane. Inserting (18) into (17) cancels `1/(varphi(q)s^2)`, the integral of `v/varphi(q)`. Subtracting the integral `c_q/s` proves (16). The `n=0` term is zero and can be excluded throughout.

The closed expression

\[
\mathcal F_q(z)=\frac{G_q(1+z)/(1+z)-G_q(1)}z
\tag{19}
\]

has a removable singularity at zero, because its analytic numerator vanishes there. Apply (15) separately to `q=1,Q`, take a common positive interval and the maximum of their two bounds, and obtain (1). This step concerns the closed expression only.

The linear growth needed in the selector follows from the existing elementary Mertens bound: `0<=lambda_q(n)<=2 Lambda(n)` and `sum_{n<=y}Lambda(n)/n<=2 log y` give

\[
|f_q(v)|\le5v+|c_q|\le C(1+v).
\tag{20}
\]

Continuity follows because the summand entering at an integer cutoff has value zero, or from the source's finite positive-part formula.

## 4. Uniform signed error and integer rounding

Freeze a coefficient `0<=c<=A^6`. For `A>=1`, (2) gives

\[
\begin{split}
f_Q(W)-cf_1(W)
&\le4D_NM A^{6-3N/2}+8C A^{7-N/2}
                      +12CN A^8e^{-\sqrt A}\\
&\le(4D_NM+8C)A^{7-N/2}+12CN A^8e^{-\sqrt A}.
\end{split}
\tag{21}
\]

The second inequality uses `6-3N/2<=7-N/2`. All constants depend only on fixed `P,N`, not on `A,c,W` or the later arithmetic choices.

Set `x1=floor(exp W)`. Symmetric rounding can be handled inside `PrimeError`, with no count-error or Chebyshev input. If `y>=2` and `n=floor(y)`, the two finite sums have exactly the same terms, so

\[
R_q(y)-R_q(n)=(1/n-1/y)\sum_{m\le n}\lambda_q(m)
                         -\log(y/n)/\varphi(q).
\]

Use `lambda_q(m)<=2 Lambda(m)<=2 log(m)` to bound the sum by `2n log n`. The first term lies between zero and `2 log(y)/y`; the second has absolute value at most `log(y/n)<=(y-n)/n<=2/y`, because `n>=y/2` and `varphi(q)>=1`. Therefore

\[
|R_q(y)-R_q(\lfloor y\rfloor)|\le 2(\log y+1)/y.
\tag{22a}
\]

For the signed combination, rounding adds at most

\[
2(1+c)(W+1)e^{-W}\le8A^8e^{-A}
\tag{22}
\]

when `W in [A,A^2]`, `A>=1`, and `c<=A^6`. Symmetric absolute rounding is necessary because the coefficient of `R_1` is negative. The existing adaptive proposal already supplies an elementary Mertens-based rounding estimate of the same sufficient order, `(4 log y+2)/y`; the constant improvement in (22a) is not claimed as a separate new simplification. Alternatively the current `26/y` Chebyshev-based estimate also works, giving `52A^6e^-A` in (22).

Let `0<epsilon<1/100` be fixed and take

\[
A=x^{\varepsilon/12},\qquad
N>14+48/\varepsilon.
\tag{23}
\]

Then

\[
A^{7-N/2}=x^{\varepsilon(14-N)/24}=o(x^{-2}).
\]

Both exponential terms in (21)–(22) are also `o(x^-2)`. A concrete choice is `N=16+ceil(48/epsilon)`, which leaves at least `epsilon/12` of exponent slack. Thus, uniformly for all the allowed coefficients, the chosen integer cutoff satisfies

\[
R_Q(x1)-cR_1(x1)\le x^{-2}
\tag{24}
\]

for every sufficiently large `x`. Its threshold can be fixed before choosing `T` and `c`.

The large numerical size of `N` causes no quantifier problem: `epsilon` is fixed before `x` tends to infinity. No uniform threshold in `epsilon` is required by the GRH endpoint.

## 5. Compatibility of the wider window with all arithmetic data

The earlier adaptive-cutoff proposal already establishes that ranks, the number field, and the sparse place set must be fixed before selecting the distant cutoff. Reuse that constructor extraction. The only additional change is its permitted interval.

1. For a fixed large integer `x`, choose `m,r,s` by `exists_isLeast_two_pow_three_pow`. These depend only on `x`.
2. Put `A=x^(epsilon/12)`. Apply the existing `Parameters.exists_eventually_isLargeScale` with its small parameter equal to `epsilon/2`. It supplies a fixed integer `n` and all lower scale conditions at `A`.
3. Choose `T` using `Parameters.exists_isSparse_of_ranks` at `A`. Then `towerDeg(s)<=#T*A^6`, while its class and forbidden-prime conditions depend on the fixed ranks, not on the later cutoff. In particular `T` is nonempty.
4. Set `c=towerDeg(s)/#T`. This is now fixed and at most `A^6`. Select `W in [A,A^2]` by (21)–(24).
5. Every lower field of `IsLargeScale` is monotone from `A` to `W`. Its one upper field is checked at `A^2=x^(epsilon/6)`:

   \[
   100(6\log W+1)\le100\varepsilon\log x+100\le\log x
   \]

   eventually, since `epsilon<1/100`. Thus the same `n` works at every `W` in the wide window. The uniform prime-window theorem is eventual in every real `W`, and `W>=A` places the selected value beyond its threshold.
6. Choose `b` as the least multiple of `q1*floor(exp W)` strictly above `exp(W^6)`, exactly as before, then choose the level primes and norm elements using the unchanged prime-window construction. The scale bounds are

   \[
   q_1x_1\mid b,\qquad
   W^6\le\log b\le W^6+1\le A^{12}+1=x^\varepsilon+1\le2x^\varepsilon.
   \]

   Since `c<=A^6<=W^6<=log b`, the fixed `T` retains the required density.
7. Apply the existing `Parameters.IsAdmissibleData.exists_hasFields` unchanged. It gives `Data` with these exact ranks, `bPlaces=T`, `x1=floor(exp W)`, and all scale, divisibility, integral-weight, and local norm conditions. In particular `W-1<=log x1<=W`; the lower scale `2e6 log x<=W` implies `x1>=x^(10^6)`; its existing bound `2e8 W<=log b` implies `10^6 log x1<=log b`; and `(log x1)^6<=W^6<=log b` gives the required log-log condition.

The coefficient in the actual data is exactly the selected one, because `Data.card_aPlaces=towerDeg(s)` and `Data.HasFields.bPlaces_heq` identifies its other place set with `T`. Neither cardinality depends on the selected `W`, on `b`, or on the later primes.

The old pointwise-PNT wrapper contained the auxiliary condition `log x1>=x^(epsilon/12)`. Our lower endpoint only gives `log x1>=x^(epsilon/12)-1`. That discarded wrapper is not needed: the combined favorable-data statement contains (24) directly. Every condition in `Data` itself is preserved.

## 6. The original arithmetic endpoint is unchanged

Write `L=log b`. Preserve the signed term in the existing arithmetic inequality:

\[
R_Q(x)\le\frac{17\varphi(Q)cL^4}{m}
                  +R_Q(x_1)-cR_1(x_1).
\]

Use `c<=L`, `L<=2x^epsilon`, `m>=sqrt x`, and (24). Then

\[
R_Q(x)\le544\varphi(Q)x^{-1/2+5\varepsilon}+x^{-2}
       \le(544\varphi(Q)+1)x^{-1/2+5\varepsilon}.
\]

The existing statement with `544 varphi(Q)+3` can therefore remain literally unchanged. The public real-cutoff statement and the zero-exclusion criterion also remain unchanged.

If the main path is to omit the elementary `Zeros/PrimeNumberTheorem` module as well, use (22a) for the real endpoint instead of its current `26/y` helper. Eventually `2(log y+1)/y<=y^(-1/2)`. With `t=-1/2+5 delta`, this is at most `y^t`; the existing floor-power inequality then gives `(2C+1)y^t` in place of `(2C+26)y^t`, absorbed by the same positive `delta` slack. The public real-cutoff statement remains unchanged. This uses only the already existing elementary weight bound in `PrimeError`; no count-error representation is required.

## 7. Lean port and incremental scope after the existing proposals

The genuinely new analytic interface can be organized into four short stages:

1. **Finite jet.** Supply real Laplace values and a fixed polynomial approximation satisfying (1). For the prime remainder, prove (16) directly by Tonelli and use the removable closed formula (19).
2. **Finite exponential selector.** Define (4), prove its CDF, prove (7) by the binomial theorem and finite interchange, prove polynomial annihilation, and obtain (9)–(14). No growing-order derivative or Gamma interface is needed.
3. **Wide arithmetic window.** Reuse the fixed-rank/fixed-place constructor from the adaptive proposal, with lower endpoint `A=x^(epsilon/12)` and upper endpoint `A^2=x^(epsilon/6)`. Only the upper `log_W_le` field needs a new monotonicity check.
4. **Signed endpoint.** Use the same combined favorable-data statement and signed remainder lemma as that proposal; retain the existing endpoint's public statement.

Relevant current-source anchors, unchanged between the original inspected source commit and the live proposal audit, are:

| File under `Lean/grh/src/` | Existing declaration or interval | Use |
| --- | --- | --- |
| `New/Reduction/Zeros/PrimeError.lean` | `sum_vonMangoldt_div_le`, 96 | Elementary linear growth. |
| same | `analyticAt_logDerivMean_of_one_le_re`, 172 | Local holomorphy of the closed expression. |
| same | `primeRemainder_eq_sum_posPart`, 198 | Nonnegative positive-part representation for Tonelli. |
| same | `LSeries_lambdaKResidueClass_eq_add_logDerivMean`, 263 | Dirichlet series at `u=1+s`, `s>0`; its proof already constructs the required summability witness. |
| same | `integral_primeRemainder`, 293 | Add the simpler real-positive identity (16) for this selector. Retain the existing complex identity where the unchanged zero-exclusion branch still uses it. |
| same | `ofReal_re_logDerivMean_one`, 335 | Existing exact normalization. |
| `New/Reduction/Zeros/PrimeError.lean` | weight bound, 83–94; positive-part formula, 198 | Direct symmetric rounding (22a); permits avoiding the count-error module. |
| `New/Reduction/Data/Existence.lean` | `exists_isSparse_of_ranks`, 498; `IsLargeScale`, 629; scale existence, 653; exact-fields bridge, 739; constructor, 825 | Preserve arithmetic choices and widen the admissible selection interval as above. |
| `New/Reduction/PrimeSums.lean` | `card_aPlaces`, 79; `totalRemainder_eq`, 177 | Freeze the exact signed coefficient before selecting `W`. |
| `New/Reduction/OneSidedBound.lean` | signed identity inside `Data.primeRemainder_le`, 53–65; integer endpoint, 125 | Same signed interface as the adaptive proposal, unchanged final bound. |

The incremental target is the **new adaptive proposal's selector**, not the old pointwise PNT route already removed by prior proposals. In `grh_adaptive_far_cutoff/report.tex`, the Gamma selection theorem occupies lines 227–327, and the derivative-rescaling adapter occupies lines 527–545. Those 120 physical TeX lines describe the previous mathematical core and adapter; they are not a Lean deletion count. The original 378-line Tauberian file, the old Perron replacement, and the signed constructor extraction must not be counted again as new savings. Exact net Lean savings require implementing and comparing both selectors.

This replacement has a meaningful stronger modular consequence despite its weaker rate: the far-cutoff proof can be expressed through **a finite polynomial approximation and finitely many real Laplace samples**. Complex Laplace continuation into a larger half-plane, high-order differentiation under its integral, Cauchy estimates, Gamma moment identities, and concentration bounds cease to be part of this selector's required proof chain. The polynomially wide arithmetic window is what makes that smaller contract sufficient. This does not claim that every complex transform or analytic-continuation lemma elsewhere in the project disappears: the unchanged zero-exclusion branch retains its own contracts.

Uniform prime windows in `Lib/Analytic/Primes.lean` remain independent inputs. Their zero-free-region dependence is not removed or counted as a saving.

## 8. Verification and limits

The accompanying exact/numerical script checks the finite-difference cancellation, kernel normalization, transform identities for real and oscillatory examples, the fixed Taylor bounds, both weighted tail estimates, the window mass bound, and the endpoint exponent arithmetic. It includes a constant-function negative control, whose transform has a pole and fails the finite-jet hypothesis. These are regression checks of the calculation, not a proof of the theorem or a Lean kernel replay.

Independent mathematical review is recorded separately in `work/independent_review/binomial_cutoff_review.md`. The proposal audit found the same binomial positivity algebra in the earlier real-sample Landau proposal, but no finite-jet/wide-window cutoff selection there or in the adaptive-cutoff report, its Gaussian appendix, or the expanded proposal corpus. Credit the prior kernel algebra while identifying this changed analytic contract and its arithmetic window as the new contribution.
