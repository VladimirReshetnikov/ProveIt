PYTHON ?= python3
TECTONIC ?= tectonic
LATEXMK ?= latexmk
PDFLATEX ?= pdflatex

.PHONY: all pdf pdf-tectonic pdf-latexmk pdf-pdflatex test experiment clean

all: pdf

pdf:
	@if command -v "$(TECTONIC)" >/dev/null 2>&1; then \
		cd paper && "$(TECTONIC)" prism_sequences.tex; \
	else \
		"$(LATEXMK)" -pdf -interaction=nonstopmode -halt-on-error -cd paper/prism_sequences.tex; \
	fi

pdf-tectonic:
	cd paper && $(TECTONIC) prism_sequences.tex

pdf-latexmk:
	$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -cd paper/prism_sequences.tex

pdf-pdflatex:
	cd paper && $(PDFLATEX) -interaction=nonstopmode -halt-on-error prism_sequences.tex
	cd paper && $(PDFLATEX) -interaction=nonstopmode -halt-on-error prism_sequences.tex

test:
	$(PYTHON) code/test_prism.py

experiment:
	$(PYTHON) code/experiment_prism.py

clean:
	$(RM) paper/prism_sequences.aux paper/prism_sequences.log paper/prism_sequences.out paper/prism_sequences.toc paper/prism_sequences.fls paper/prism_sequences.fdb_latexmk
