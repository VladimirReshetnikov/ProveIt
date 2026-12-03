# Build and verification

- `make pdf`: pdfLaTeX run twice, completed successfully.
- PDF rendered in the provided PDF renderer; page contact sheet inspected. No visible clipping or overlap in the inspected render. The final build reports one harmless 0.89 pt overfull line in a lemma; no substantive clipping was visible.
- `python code/verify.py`: PASS, 253 exact rational checks; see `verification.json`.
- The final archive includes neither LaTeX intermediate files nor rendered proof pages; it includes the compiled document and all reproduction sources.
