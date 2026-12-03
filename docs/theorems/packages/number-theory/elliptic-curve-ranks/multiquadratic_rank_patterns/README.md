# Minimal elliptic-curve rank patterns in real multiquadratic extensions

- `rank_patterns.tex`: complete human-readable proof and references.
- `rank_patterns.pdf`: compiled nine-page article.
- `check_boolean.py`: standard-library-only exact checks of finite Boolean identities and the gate synthesis algorithm.
- `checks.txt`: output from running the script.
- `sources.txt`: repository file provenance.

Build the article using `pdflatex -interaction=nonstopmode -halt-on-error rank_patterns.tex` twice. Run the computational checks with `python3 check_boolean.py`.

The theorem is a rigorous deduction **assuming** the two recent OpenAI results as requested. The necessity theorem about root numbers uses only classical facts. The examples specify local classes and prove existence of global fields and curves; they are not certificates of specific numerical twisting parameters. The script checks Boolean identities only; neither a Lean proof nor numerical elliptic-curve rank certification is included. The focused literature search does not establish priority.
