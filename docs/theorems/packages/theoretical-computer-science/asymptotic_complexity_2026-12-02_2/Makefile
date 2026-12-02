PYTHON ?= python3

.PHONY: all pdf pdf-tectonic check diagnostics figures example clean

all: pdf

pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error research.tex

pdf-tectonic:
	tectonic --keep-logs research.tex

check:
	$(PYTHON) code/verify_tensor.py --skip-diagnostics
	$(PYTHON) code/verify_game_certificates.py
	$(PYTHON) code/generate_batch.py

diagnostics:
	$(PYTHON) code/verify_tensor.py

figures:
	$(PYTHON) code/make_figures.py

example:
	$(PYTHON) code/generate_batch.py

clean:
	latexmk -c research.tex
