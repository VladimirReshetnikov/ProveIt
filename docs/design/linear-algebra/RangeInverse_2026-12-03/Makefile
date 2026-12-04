PYTHON ?= python3
LATEX ?= pdflatex

.PHONY: all verify pdf clean
all: verify pdf

verify:
	$(PYTHON) code/verify.py
	$(PYTHON) verification/check_generalizations.py
	$(PYTHON) code/demo.py

pdf:
	$(LATEX) -interaction=nonstopmode -halt-on-error paper.tex
	$(LATEX) -interaction=nonstopmode -halt-on-error paper.tex

clean:
	rm -f paper.aux paper.log paper.out paper.fdb_latexmk paper.fls

