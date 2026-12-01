PYTHON ?= python3
LATEX ?= pdflatex
PAPER = deterministic_global_rigidity

.PHONY: all pdf verify figure clean
all: pdf verify

pdf:
	$(LATEX) -interaction=nonstopmode -halt-on-error $(PAPER).tex
	$(LATEX) -interaction=nonstopmode -halt-on-error $(PAPER).tex

verify:
	$(PYTHON) code/generate_examples.py

figure:
	$(PYTHON) code/make_figure.py

clean:
	rm -f $(PAPER).aux $(PAPER).log $(PAPER).out $(PAPER).toc

