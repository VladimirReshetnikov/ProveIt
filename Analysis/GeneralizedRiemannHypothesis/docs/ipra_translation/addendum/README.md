# Dirichlet GRH in iPRA

Start with **report.pdf**. Sections 2–5 contain the scale, packet and point-one results. Sections 6–9 address short columns, rank and local denominator costs. Section 10 gives the formal development order and the status of all 21 obligations in the starting ledger.

The archive develops mathematical reductions toward `Prf PRAAx [] RiemannIPRA.GRH`. The uniform automorphic determinant bound in a conservative intermediary and the closed object proof remain open. Finite arithmetic examples exercise the reductions, and the two native certificates prove the specific scalar sequents listed in `native/README.md`.

## Reproduce the checks

From the directory containing this README, run:

```sh
python3 -B verify.py
```

Use Python 3.10 or later, with assertions enabled. The scripts require only the standard library. The runner rebuilds the native proof trees, compares them with the archived packets, checks their sequents and rejects six deliberately damaged controls. Normal output is recorded in `provenance/replay.txt`. It also runs the selector, packet, phase, local-budget, ray-class and correlation examples. These checks run offline.

## Rebuild the report

With a standard TeX Live installation containing the LaTeX packages listed in the preamble:

```sh
latexmk -pdf report.tex
```

Alternatively run `pdflatex report.tex` until the cross-references stabilize. Keep the `sections` directory alongside the main source.

## Sources and files

| Path | Contents |
|---|---|
| `report.tex`, `sections/*.tex` | Complete editable paper |
| `code/` | Exact arithmetic examples and negative controls |
| `native/` | Native scalar proof certificates, generator, checker, upstream license and documentation |
| `provenance/endpoint-pin.json` | Upstream formula tree and defining source blob IDs |
| `provenance/upstream-obligations.tsv` | Starting ledger, reproduced byte for byte |
| `provenance/sources.tsv` | Paths, Git blob IDs and revision-specific links |
| `provenance/replay.txt` | Expected output from the supplied runner |

The starting translation is pinned to commit `9a208564404180e10f8d4a953028673a18f0b547`. Its endpoint manifest records the earlier source revision `dfb23ca4949d4f8768d5a2db872459e5a5c729ec`. The analytic Lean sources were inspected at the named revision. The original Lean projects were not rebuilt for this report.
