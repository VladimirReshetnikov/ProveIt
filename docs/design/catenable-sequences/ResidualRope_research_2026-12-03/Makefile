PYTHON ?= python3
PDFLATEX ?= pdflatex
TECTONIC ?= tectonic

.PHONY: all test certificate experiment demo pdf pdf-tectonic pdf-pdflatex clean

all: test experiment pdf

certificate:
	$(PYTHON) code/certify_family.py

test: certificate
	$(PYTHON) code/test_residual_rope.py
	$(PYTHON) code/demo_modes.py

experiment:
	$(PYTHON) code/experiment_residual_rope.py

demo:
	$(PYTHON) code/demo.py

pdf:
	@if command -v $(TECTONIC) >/dev/null 2>&1; then $(MAKE) pdf-tectonic; else $(MAKE) pdf-pdflatex; fi

pdf-tectonic:
	cd paper && $(TECTONIC) residual_rope.tex

pdf-pdflatex:
	cd paper && $(PDFLATEX) -interaction=nonstopmode -halt-on-error residual_rope.tex
	cd paper && $(PDFLATEX) -interaction=nonstopmode -halt-on-error residual_rope.tex

clean:
	rm -f paper/residual_rope.aux paper/residual_rope.log paper/residual_rope.out paper/residual_rope.toc
