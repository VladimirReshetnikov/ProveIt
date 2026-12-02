# Sources

## Catalog inputs (used as black boxes, not verified)

All paths are under `docs/theorems/web/openai/` in ProveIt at commit `fb9efe1`; the catalog
pins `openai/math` at commit `3344da5`.

| Input | Catalog file | Statement used |
|---|---|---|
| A | `probability-and-statistical-mechanics/212-planar-first-passage-geometry/212.1-…` | Theorem `thm:main`: iid atomless nonnegative weights on Z² with E[min(X₁..X₄)²] < ∞ have almost surely no bigeodesic. |
| B | `group-theory/246-cannons-conjecture/246.1-…` | Theorem `thm:main` and Corollary `cor:torsion-free`: a hyperbolic group with boundary S² acts properly and cocompactly on H³ with finite kernel. |
| C | `number-theory/005-irrationality-of-catalans-constant/005.1-…` | Theorem `thm:main`: Catalan's constant is irrational. |
| D | `algebraic-and-complex-geometry/032-the-rational-hodge-conjecture-for-cm/032.1-…` | Theorem `thm:cm`: rational Hodge conjecture for complex CM abelian varieties, all codimensions. |
| E | `mathematical-physics/273-the-entropy-photon-number-inequality/273.1-…` | Corollary `cor:thermal-attenuator` with N_B = 0: S(E_η^{⊗n}(ρ))/n ≥ g(η g⁻¹(S(ρ)/n)) for finite-energy n-mode ρ. |
| F | `operator-algebras/287-isomorphism-of-the-free-group-factors/287.1-…` | Theorem `thm:main` and Corollary `cor:all-interpolated`: all interpolated free group factors are isomorphic. |

## Published bridges and how they were checked

| Section | Bridge | Check made for this package |
|---|---|---|
| 2 | Newman, *Topics in disordered systems*, Props 1.1–1.2 (walls ↔ bigeodesics) | Reproved in full in the paper (Lemma 2.2, Prop. 2.3). Damron–Hanson, arXiv:1512.00804 §2.3 opened to confirm the attribution. |
| 3 | Kapovich–Kleiner (carpet ⇐ Cannon) | Confirmed through Haïssinsky arXiv:1302.2219 ("implied by the Cannon conjecture [KK, Thm. 5, Cor. 13]") and Groves–Manning–Sisto arXiv:1612.03497 §1. The Kapovich–Kleiner paper itself was not opened. |
| 3 | Groves–Manning–Sisto, Cor. 1.4 (relative ⇐ Cannon) | arXiv:1612.03497 opened; Conjecture 1.3 and Corollary 1.4 read. |
| 3 | Haïssinsky, Thm 1.13 | arXiv:1302.2219 opened; Conjecture 1.6, Theorems 1.9, 1.10, 1.13, Cor. 1.14, 1.18 read. |
| 3 | Bestvina–Mess (PD(3) ⇒ S² boundary) | Confirmed through Tshishiku–Walsh arXiv:1710.09018 and Lück's survey; corollary number from memory. |
| 4 | Borel's covolume formula; octahedral decompositions | Formula evaluated numerically in `verify/hyperbolic_volumes.py`; volumes 4G and 8G confirmed against Agol arXiv:0804.0043 and standard tables. Theorem number in Maclachlan–Reid from memory. |
| 5 | Pohlmann 1968 (Hodge ⇔ Tate for CM type) | Confirmed through Milne's survey of Tate's work (arXiv:1210.7459) and Milne's papers on Lefschetz motives. |
| 6 | Guha–Shapiro–Erkmen, PRA 76, 032303 | arXiv:0706.3416 opened: Strong Conjecture 2, region (16)–(17), achievability unconditional, converse conditional. arXiv:0710.5666 opened: EPnI ⇒ the conjecture. |
| 6 | Wilde–Hayden–Guha | arXiv:1206.4886 and arXiv:1105.0119 opened: regions and the statement that the converse assumes Strong Conjecture 2 for the channel and its complement. |
| 7 | Dykema, Duke 69 (1993) | arXiv:funct-an/9211013 abstract and §1 read. |
| 7 | Popa–Shlyakhtenko, Acta 191 (2003) | Statement read from the published first page. |
| 7 | Guionnet–Shlyakhtenko, Invent. 197 (2014) | Abstract read. |

## Novelty checks

`grep` over all `.md` files in `web/` and all `.tex`/`.md` files in `packages/` for: disordered
ferromagnet, ground state (in family 212), bigeodesic, Sierpiński, Poincaré duality group,
Kapovich, Wall, Whitehead link, hyperbolic volume, Pohlmann, number field (in family 032),
broadcast, trade-off, wiretap (in family 273), subfactor, planar, PSL, free product,
q-Gaussian (in family 287). No hit states any of the consequences in the paper. The package
`minimax_bosonic_networks_2026-12-01` uses family 273 for a different purpose.
