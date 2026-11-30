# Dirichlet GRH in intuitionistic primitive recursive arithmetic

**Translation addendum IX.** Open **report.pdf** for the mathematical report. **report.tex** is its source entry point. The comparison uses ProveIt commit e34eaa298ffae084be3878b092d17914a13c464f, including the merged iPRA translation and its eighth addendum.

The target is the repository judgment “Prf PRAAx [] RiemannIPRA.GRH”. For m = d₀ + 1 and y = t + 100, the modules prove the literal excess is zero whenever 36²y³ ≤ 4000²(m+1)⁸. A second closed object derivation proves that the full sentence is equivalent in iPRA to the same equality restricted to the strict complementary range. The Lean replay audits 47 named declarations in six new modules. The report proves a larger elementary range on paper, certifies a low-height zero-free region and gives two ways of testing the actual short columns used in the common determinant. The uniform marked automorphic inputs and the unrestricted judgment remain open.

| Folder | Contents |
| --- | --- |
| endpoint/ | Object derivations about the literal root-degree scan, prime product, binary floors and a restricted GRH sentence. |
| kernel/ | Carry-free integer convolution, packed polynomial coefficient transfer and bridges to the literal divisor masks. Exact tests of successive residuals. |
| analytic/ | Euler–Maclaurin approximant, exact fixed-point Horner verification of full rectangles for thirteen Dirichlet characters, and object arithmetic for its error bounds. |
| source/ | Exact paired-jet valuation under the source normal form, finite-level membership tests and periodic gain computation on marked tower labels. |
| coupled/ | Recovery of original blocks and word labels by exterior multiplication, tests in small residue fields, and primal/dual determinant-height comparisons. |
| provenance/ | Individual status and outstanding inputs for all 21 obligations, exact primary-source blob IDs, and aggregate replay records. |

## Reproduce the checks

Use Python 3.10 or later with SymPy installed. Run:

~~~sh
python3 -B verify.py
~~~

The program regenerates the complex-character certificate from exact rational arithmetic and checks equality with the supplied JSON. It then runs the residual factor, normalized jet, labelled exterior, finite-field chart, and height calculations. Python optimization must be disabled because the finite replays use assertions. The output is included in provenance/finite-replay.txt.

For the proof terms use a clean ProveIt checkout at the pinned revision. Initialize the root project's dependencies according to its Lake manifest, including the matching mathlib sources. The root arithmetic project uses Lean 4.32.0. From this folder run:

~~~sh
python3 provenance/check_sources.py /absolute/path/to/ProveIt
python3 -B verify_lean.py /absolute/path/to/ProveIt
~~~

An explicit Lake executable may be passed with the option --lake /path/to/lake. The verifier checks the commit and Lake dependency revisions, builds the arithmetic imports, applies the repository's own part-5 import adapter to the earlier supplemental files, and compiles the new files unchanged in a fresh temporary directory. Part 7 has moved under artifacts/part-7 in the pinned revision. The verifier resolves its imports there. It checks the printed host axiom dependencies against propext, Classical.choice and Quot.sound. Object results are proofs under PRAAx. The list of host axioms alone does not determine their object statements. See provenance/lean-replay.txt for all accepted declarations. The analytic Lean project uses a separate Lean 4.35.0 toolchain and was reviewed at source level.

To rebuild the PDF on a standard TeX Live installation with pdfLaTeX:

~~~sh
pdflatex -halt-on-error report.tex
pdflatex -halt-on-error report.tex
pdflatex -halt-on-error report.tex
~~~

The source uses Latin Modern, AMS, mathtools, microtype, geometry, booktabs, tabularx, longtable, enumitem, fancyhdr and hyperref. Running “sha256sum -c SHA256SUMS” checks the distributed bytes after extraction. Rebuilding the PDF may change its byte hash.
