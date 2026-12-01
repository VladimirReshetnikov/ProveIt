# Bounded novelty audit

**Date:** 30 November 2026.

**Candidate:** One infinite finitely presented simple group S of type F-infinity, containing every word-hyperbolic group, such that for every field K,

`K[S] directly finite <=> K[S] stably finite <=> char(K)=0`.

For every finite alphabet A with |A|>=2, A^S admits a proper SFT retract conjugate to A^S, realized by an injective nonsurjective cellular automaton with a cellular-automaton left inverse.

## Conclusion of this audit

No occurrence of this **joint same-group statement** was found in the inspected primary sources or targeted searches. That is not a priority certificate. It is appropriate to present the result as a proved synthesis, with novelty unconfirmed. The underlying original conjecture counterexamples and the simple-overgroup theorem supply the major new mathematical inputs. Do not describe this work as the first result, a verified breakthrough, or a new resolution of Kaplansky's or Gottschalk's original conjecture.

## What is already in the literature

1. **Original OpenAI F-infinity consequence.** Source197's characteristic-two manuscript already has Corollary7.4, a nonsurjunctive/nonsofic group U of type F-infinity with scalar one-sided-inverse witnesses. It does **not** assert simplicity. Its Proposition7.2 also already gives the finite-memory left inverse, proper SFT image, and excluded point-indicator. Those dynamical features alone are not new.

   Pinned primary source at commit `3344da59991ed94f9ba711217b29c1d760badfa6`:
   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Counterexample-to-Kaplanskys-Direct-Finiteness-Conjecture-in-Characteristic-Two-September-23-2026/build/sections/06-cellular-automata.tex

2. **Simple F-infinity overgroups.** Source250 states that every finitely generated group with decidable word problem embeds in a nontrivial simple group of type F-infinity. The introduction does not state the candidate joint conclusion or a nonsurjunctivity consequence.

   Pinned primary source:
   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Simple-F-infinity-overgroups-of-groups-with-decidable-word-problem-September-23-2026/build/sections/introduction.tex

3. **All-prime families of hyperbolic counterexamples.** Jaikin-Zapirain, arXiv:2611.08268v1, Theorem1.1, gives for each prime p a hyperbolic G_p with F_p[G_p] not directly finite. Full-text checks found no simple-group, common-group, or surjunctivity conclusion. Corollary2.5 states stable finiteness in characteristic zero for every group.

   https://arxiv.org/abs/2611.08268
   https://arxiv.org/html/2611.08268v1

   Mghirbi--Douglas, arXiv:2611.04599v1, independently gives such a family with torsion-free G_p and finite two-dimensional classifying spaces. Its full related-work and consequences sections contain no simple-group/common-group conclusion. It already proves the original OpenAI torsion example is CAT(0) in Section9.

   https://arxiv.org/abs/2611.04599
   https://arxiv.org/html/2611.04599v1

   Bunina--Lee--Miasnikov--Muliarchyk, arXiv:2610.22536v1, gives finitely presented G_p with prime-field witnesses for every odd p, without hyperbolicity. No simple-group or surjunctivity discussion occurs in the checked full text.

   https://arxiv.org/abs/2610.22536
   https://arxiv.org/html/2610.22536v1

4. **Existing simple F-infinity nonsofic groups.** Sauer--Schesler, with Fournier-Facio's appendix, arXiv:2610.09524v2, proves that higher Brin--Thompson nV groups are nonhyperlinear and hence nonsofic for sufficiently large n. These are simple and of type F-infinity. Neither nonsurjunctivity nor failure of all positive-characteristic group algebras is asserted in the checked abstract and author's linked account. Thus simple F-infinity nonsofic groups alone are already known.

   Primary author page: https://romansauer.net/papers/
   Paper: https://arxiv.org/abs/2610.09524
   Author's account: https://proofsandprompts.com/2026/09/25/from-non-sofic-to-non-hyperlinear-groups-the-new-messiness-of-discovering-and-announcing-big-results/

## Classical packaging and its attribution

Epstein--Holt's hyperbolicity procedure on finite presentations terminates exactly for hyperbolic groups and constructs automatic structures giving WP solvers. Dovetailing it gives a computable list containing all hyperbolic groups with uniform WP. Their countable free product is computable. Darbinyan embeds any countable computable group into a two-generator group with decidable WP. Source250 then supplies S. These embedding/algorithmic mechanisms are existing theorems, not new contributions of this synthesis.

- Epstein--Holt, *Computation in word-hyperbolic groups*, IJAC11(4) (2001), 467--487; preprint https://arxiv.org/abs/math/9811012 and full https://arxiv.org/pdf/math/9811012, especially Section2 (computed automata solve WP) and Section3 (recognition).
- Darbinyan, *Group Embeddings with Algorithmic Properties*, Communications in Algebra (2015), DOI10.1080/00927872.2014.955579; primary https://arxiv.org/abs/1708.04397.

Using all hyperbolic groups avoids silently assuming that abstract existence of a group with decidable WP for each p supplies a uniform algorithm. No such nonuniform-to-uniform inference is needed.

## Queries and scope

Both search engines were used, including recent searches with 65-, 100-, or110-day windows. Queries included:

- `"nonsurjunctive" "simple" group`, `"non-surjunctive" "simple" group`;
- `"Kaplansky" "simple groups" 2026`;
- `"direct finiteness" "all primes" group`;
- `"direct finiteness" "same group"`, `"single group" "direct finiteness"`;
- `"same group" "Kaplansky" "prime"`;
- `"group" "directly finite" "if and only if" "characteristic zero"`;
- `"simple" "direct finiteness" "positive characteristic"`;
- `"surjunctive" "all finite alphabets" "simple"`;
- `"non-surjunctive" "Boone"`;
- GitHub repository search for `simple` together with `surjunctive`.

The exact characteristic dichotomy did not produce a matching same-simple-group result. Search results do include classical characteristic-zero finiteness, the separate G_p families, source197's F-infinity corollary, and coefficient-field equivalence for stable finiteness at a fixed p (Bradford--Fournier-Facio, 2024). The latter is different from constructing one group failing in every positive characteristic. Recent indexing gaps and unstated easy consequences remain possible.

## Presentation limits

S is not claimed torsion-free or hyperbolic; it contains every finite group. Its finite presentation is obtained existentially through embedding theorems and is not a small displayed presentation. The complete synthesis is not Lean-verified merely because some source inputs are. Characteristic-zero stable finiteness is classical and applies to all groups; the synthesis supplies simultaneous positive-characteristic failures in the same structurally restricted group. The final manuscript strengthens the every-alphabet step by lifting prime-field pairs to Z/nZ using nilpotent correction and Chinese remainders. This also gives absorption on every finite cyclic alphabet.
# Quantitative addition

The separately proved universal support-size estimate and its closest prior
work are documented in `support_growth_novelty_audit.md`. In particular,
Ceccherini-Silberstein--Coornaert--Phung (2025), Theorem 2.3 and Lemma 3.1,
already provide the qualitative field-transfer and bounded-support encoding
mechanism; Mghirbi--Douglas (2026), Proposition 8.3, provides the varying-group
finite-pattern analogue for zero divisors. The explicit arithmetic estimate
is derived here from Krick--Pardo--Sombra (2001), Theorem 1. No priority claim
is certified by the search.

