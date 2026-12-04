PYTHON ?= python3

.PHONY: all paper test figures example clean
all: paper

paper: paper.pdf

paper.pdf: paper.tex $(wildcard paper/*.tex) figures/kernel_example.pdf
	@mkdir -p build
	@if command -v tectonic >/dev/null 2>&1; then \
		tectonic --keep-logs --outdir build paper.tex; \
	else \
		latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build paper.tex; \
	fi
	cp build/paper.pdf paper.pdf

test:
	$(PYTHON) code/test_deviation_forest.py --output validation.json
	$(PYTHON) code/test_monoid_oracle.py
	$(PYTHON) code/check_forest_lemmas.py
	$(PYTHON) code/benchmark.py --output benchmark.json

figures:
	$(PYTHON) code/make_figure.py

example:
	$(PYTHON) code/example.py

clean:
	rm -rf build code/__pycache__
