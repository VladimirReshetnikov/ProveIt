PYTHON ?= python3

.PHONY: all test experiments paper paper-tectonic example

all: test paper

test:
	$(PYTHON) -m unittest discover -s tests -v

experiments:
	$(PYTHON) experiments/run_experiments.py

paper:
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error cdfmerge.tex
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error cdfmerge.tex

paper-tectonic:
	cd paper && tectonic --keep-logs cdfmerge.tex

example:
	$(PYTHON) example.py
