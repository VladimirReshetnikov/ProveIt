# Sources used

Repository states read on 1 December 2026.

| Repository | Commit | What is used |
|---|---|---|
| `openai/math` | `3344da59991ed94f9ba711217b29c1d760badfa6` | `preprints/The-rational-Hodge-conjecture-for-CM-abelian-varieties-October-6-2026`: Corollary 8.3 (Input T: Tate conjecture for abelian varieties over finite fields, and numerical = l-adic homological equivalence) and Corollary 8.4 (Input H: Hodge standard conjecture for abelian varieties). Both are deduced there from Theorem 1.1 (Hodge conjecture for CM abelian varieties) by Milne's theorems. |
| `AxiomMath/erh-totally-real` | `c578e9b1b80b7d649bde82eb8f0ff02d176ae301` | Not used. |
| `anthropics/formal-math` | `487d55985d80f85f6b749248c513ec43eae38336` | Not used. |
| `VladimirReshetnikov/ProveIt` (`docs/incoming`) | `54a9cdada0b4ff384acfbdb3c1cc2460853daf12` | Not used in proofs. Searched, with `openai/math`, to check that the results are not already recorded there (no mention of Kahn's theorem, Parshin's conjecture, Kimura finite-dimensionality or Lichtenbaum's conjectures in connection with the Hodge manuscript). |

Nothing in these repositories was re-verified. No Lean code was built.

Published literature: Kahn (2003), Kimura (2005), André–Kahn (2002), Jannsen (1992), Deligne (1974, 1980),
Tate (1966), Bloch (1986), Soulé (1984), Geisser (1998), Quillen (1972). Statements of Kahn's paper were
read from arXiv:math/0205158 and the published version on the author's web page.

A first candidate, completeness of Euler's list of 65 idoneal numbers from GRH for real Dirichlet
characters, was dropped: it is already noted in OpenAI's 11/12 quasi-Riemann-hypothesis manuscript.
