# Six cross-field consequences of the ProveIt theorem catalog (1 December 2026)

One paper (14 pages) deriving six consequences of theorems claimed in `openai/math`, as
catalogued under `docs/theorems/web` of ProveIt (commit `fb9efe1`). Each consequence crosses
a subject boundary, and none of them is stated in the catalog or in the 170 existing packages.

**Status.** Every statement is conditional on the cited catalog theorem, used as a black box
and not verified here. The deductions are complete. The bridges are published theorems by
other authors; the paper cites them at each use. The scripts are sanity checks, not proofs.

## Contents

| File | What it is |
|---|---|
| `paper.tex`, `paper.pdf` | The paper. |
| `SOURCES.md` | Exact catalog statements used, the published bridges, and how each was checked. |
| `verify/*.py` | Three scripts (numpy and scipy only). |
| `verify/outputs/*.txt` | Recorded output of each script. |

## Results

| § | Catalog input | Consequence |
|---|---|---|
| 2 | 212: no bigeodesics in planar first-passage percolation | **Thm 2.1** The disordered Ising ferromagnet on Z² has exactly two ground states. **Thm 2.4** Finite-volume domain walls avoid every fixed window, for all boundary conditions. **Thm 2.5** Zero-temperature limits of Gibbs measures are mixtures of the two constant states. Self-contained proofs (Lemma 2.2, Prop. 2.3). |
| 3 | 246: Cannon's conjecture | **Thm 3.2** Hyperbolic PD(3) groups are closed hyperbolic 3-manifold groups (Wall's problem, hyperbolic case). **Thm 3.3** Kapovich–Kleiner conjecture for Sierpiński carpet boundaries. **Thm 3.4** Toral relative Cannon conjecture. **Thm 3.5** Haïssinsky's planar-boundary conjecture for groups without 2-torsion. |
| 4 | 005: Catalan's constant is irrational | **Thm 4.1** Irrational hyperbolic volumes: Whitehead link (4G), Borromean rings (8G), Picard orbifold (G/3), every arithmetic Kleinian group with invariant trace field Q(i), and infinitely many commensurability classes of closed manifolds. |
| 5 | 032: Hodge conjecture for CM abelian varieties | **Thm 5.1** Tate conjecture in all codimensions for CM abelian varieties over number fields. **Cor 5.2** The same for varieties whose motive is cut out of a CM abelian variety (products of CM-Jacobian curves, Fermat hypersurfaces). |
| 6 | 273: entropy photon-number inequality | **Thm 6.1** Capacity region of the pure-loss bosonic broadcast channel. **Thm 6.3** Trade-off capacity regions (classical–quantum–entanglement and public–private–key) of the pure-loss channel for η ≥ 1/2. |
| 7 | 287: L(F₂) ≅ L(F₃) | **Thm 7.1** L(G∗H) ≅ L(F₂) for nontrivial countable amenable G, H with \|G\|+\|H\| ≥ 5, so L(PSL₂(Z)) ≅ L(F₂); every subfactor standard invariant is realised with both factors ≅ L(F₂); q-Gaussian algebras for small \|q\|. |

Section 8 of the paper lists ten neighbouring implications that were examined and either do
not follow (Potts ground states, Hooley's asymptotic for Artin's conjecture, Fermat over
imaginary quadratic fields, ratios of hyperbolic volumes) or are already recorded elsewhere.

## How strong are these, honestly

- Sections 3, 5, 6 and 7 are short deductions through theorems that were proved, in part, to
  make exactly these implications available (Kapovich–Kleiner, Groves–Manning–Sisto, Pohlmann,
  Guha–Shapiro–Erkmen, Dykema, Popa–Shlyakhtenko). The contribution is noticing that the
  catalog supplies the missing hypothesis and writing the glue.
- Section 2 is self-contained: the wall–geodesic duality is Newman's, and it is proved in full.
- Section 4 is immediate from the volume formulas once Catalan's constant is irrational.
- Lemma 3.1 (the virtual form of Cannon's conjecture for groups with torsion) and Lemma 6.2
  (convexity of g(η g⁻¹(x))) are proved in the paper.

## Reproducing the checks

    python3 verify/ground_state_duality.py          # about 20 s; add --quick for a short run
    python3 verify/hyperbolic_volumes.py
    python3 verify/bosonic_capacity.py

Recorded results:

- Ground states: in 40 of 40 random 4×4 boxes (65 536 configurations each) the Dobrushin
  ground-state energy equals the dual first-passage time and the set of unsatisfied edges is
  the dual geodesic. For boxes of side 16, 32, 64, 128, 256 the wall meets a fixed 5×5 central
  window with frequency 0.85, 0.63, 0.44, 0.30, 0.19, and its maximal deviation is
  0.46–0.49 × n^(2/3).
- Volumes: 8Λ(π/4) = 4G to 9e-16; lattice sum for ζ_{Q(i)}(2) agrees with π²G/6 to 4e-13;
  Humbert covolume G/3 = 0.305321864726.
- Capacity: the derivative ratio of Lemma 6.2 is increasing on a grid of 160 001 points for
  nine values of η; 0 violations of the converse inequality in 20 000 random thermal
  ensembles; at η = 0.8, N = 5 the region beats time-sharing by up to 0.14 nats per use.

## Citation caveats

Theorem numbers quoted from sources that were opened for this package: Haïssinsky
(arXiv:1302.2219: Conj. 1.6, Thm 1.13, and his attribution "[KK, Thm. 5, Cor. 13]" for the
carpet implication), Groves–Manning–Sisto (Conj. 1.3, Cor. 1.4), Guha–Shapiro–Erkmen
(Strong Conjecture 2, region (16)–(17)), Wilde–Hayden–Guha (regions (3)–(4), dependence on
Strong Conjecture 2), Popa–Shlyakhtenko, Dykema, Damron–Hanson §2.3. Theorem numbers quoted
from memory and not re-opened: Bestvina–Mess Cor. 1.3, Deligne 2.9 and 2.11,
Maclachlan–Reid Thm 11.1.3, Agol Thm 1.1, Thurston's notes §§3.3–3.4 and 7.2. The statements
themselves are standard; only the numbering should be rechecked before formal citation.
