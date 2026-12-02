# Source map and contribution boundary

## Pinned repository snapshot

ProveIt was inspected at commit
102645a403590ae717752071c17419bd54209d16 on December 1, 2026.
Its web catalog pins the relevant OpenAI manuscripts to commit
3344da59991ed94f9ba711217b29c1d760badfa6.

The arithmetic results below are deductions from the repository premises
accepted in the research request. This package does not independently
reprove Goldfeld's conjecture, the BSD formula, or the source's realization
theorem.

## Arithmetic premises

**RankPatterns — principal input.** ProveIt,
*A sharp classification of minimal elliptic-curve rank patterns in real
multiquadratic extensions*, November 30, 2026.
Theorem “Classification and universality,” the character-rank formula,
and Corollary “Finite local spectrum for a fixed curve.”

[Exact pinned source](https://github.com/VladimirReshetnikov/ProveIt/blob/102645a403590ae717752071c17419bd54209d16/docs/theorems/packages/multiquadratic_rank_patterns/rank_patterns.tex)

Used for simultaneous realization of every allowed quadratic pattern by
actual constituent ranks; infinitely many collectively linearly disjoint
totally real fields; full BSD in every intermediate field; and the
finite-dimensional local quotient for a fixed curve.

**OpenAI 006.1 — underlying density input.**
*Goldfeld's analytic density conjecture and the 2-converse for elliptic
curves*, October 7, 2026.

[Pinned web statement](https://github.com/VladimirReshetnikov/ProveIt/blob/102645a403590ae717752071c17419bd54209d16/docs/theorems/web/openai/number-theory/006-goldfelds-conjecture-densities-and-mean/006.1-goldfelds-analytic-density-conjecture.md)

The source states analytic rank-zero and rank-one half densities for signed
squarefree twists and the unrestricted 2-Selmer converse. The rank-pattern
paper supplies the argument turning density information into simultaneous
prescribed patterns. The present paper uses that completed bridge.

**OpenAI 002.1 — underlying full-BSD input.**
*Exact Birch–Swinnerton-Dyer Formula from Low Selmer Corank*,
October 7, 2026.

[Pinned web statement](https://github.com/VladimirReshetnikov/ProveIt/blob/102645a403590ae717752071c17419bd54209d16/docs/theorems/web/openai/number-theory/002-the-full-bsd-formula-from-low-selmer/002.1-exact-birch-swinnerton-dyer-formula.md)

The hypothesis is low full prime-power **Selmer corank**, not merely a
bound on Mordell–Weil rank. The web catalogs for both families 002 and 006
say that no family-specific Lean proof is listed. No independent Lean
verification of these premises is claimed here.

## Earlier ProveIt result distinguished from this paper

*A two-scale law for elliptic ranks across multiquadratic subfields*
already proves a total-rank spectrum and a census over index-two subfields.

[Pinned predecessor](https://github.com/VladimirReshetnikov/ProveIt/blob/102645a403590ae717752071c17419bd54209d16/docs/theorems/packages/proved_extensions_rank_and_recombination/rank_spectrum/rank_spectrum.tex)

The present sampling includes every degree-2^k intermediate field, with k
and its ambient codimension both tending to infinity. Its asymptotic laws,
quantitative restriction estimate, exact Grassmannian census, complement
duality, and fixed-curve concentration are the additional conclusions.

## Classical probability and coding-theory ingredients

**Sloane–Berlekamp.** N. J. A. Sloane and E. R. Berlekamp,
“Weight Enumerator for Second-Order Reed-Muller Codes,” IEEE Transactions
on Information Theory 16(6) (1970), 745–751.

[Author-hosted original paper](https://neilsloane.com/doc/Me6.pdf)

The exact quadratic-code weight distribution is classical. This package
includes elementary derivations with the constant-zero convention needed
for a base-rank-zero elliptic curve; it does not claim discovery of
second-order Reed–Muller weights.

**Poonen–Rains.** B. Poonen and E. Rains,
“Random maximal isotropic subspaces and Selmer groups,”
Journal of the American Mathematical Society 25 (2012), 245–269.
Proposition 2.22(a),(c).

[Author-hosted paper](https://math.mit.edu/~poonen/papers/selmer.pdf) ·
[arXiv:1009.0287](https://arxiv.org/abs/1009.0287) ·
[DOI](https://doi.org/10.1090/S0894-0347-2011-00710-8)

The parity-conditioned underlying random-matrix distributions already
have identical moments. That phenomenon is credited here rather than
presented as a new probability theorem.

**Wood.** Melanie Matchett Wood,
“Probability theory for random groups arising in number theory,”
Proceedings of the International Congress of Mathematicians 2022,
vol. 6, 4476–4508, DOI 10.4171/ICM2022/145.

[Full article](https://ems.press/content/book-chapter-files/33302?nt=1)

Section 2.2, “When uniqueness fails,” formula (2.7), Theorem 2.8,
and Corollary 2.12 discuss the even/odd alternating-matrix laws and their
identical moments.

## Nearby arithmetic statistics, with different sampling

Jinzhao Pan and Ye Tian,
*On the Distribution of 2-Selmer ranks of Quadratic Twists of Elliptic
Curves over Q*, [arXiv:2503.21462](https://arxiv.org/abs/2503.21462), 2025,
studies 2-Selmer groups in twist families using alternating matrices with
holes. Ross Paterson,
*The Failure of Galois Descent for p-Selmer Groups of Elliptic Curves*,
Math. Proc. Cambridge Philos. Soc. 177 (2024), 185–218,
[DOI](https://doi.org/10.1017/S0305004124000197), fixes field extensions and
averages over elliptic curves ordered by height.

Those works do not supply the present ensemble: ordinary Mordell–Weil
ranks under uniform sampling of the specified-degree subfields of one
realized pair (E_m,K_m).

## Scope of the proposed novelty

The contribution is the arithmetic realization and sampling theorem,
together with its quantitative and exact finite-dimensional consequences.
The underlying code weights, alternating-matrix laws, and their
same-moment parity phenomenon are classical.

A focused source search found no direct duplicate of the full
ordinary-rank uniform-subfield theorem. This is a qualified novelty
assessment, not a guarantee of worldwide priority or a claim to have
settled a named open conjecture. The curves vary with the ambient
dimension; the fixed-curve theorem explains why that distinction matters.

