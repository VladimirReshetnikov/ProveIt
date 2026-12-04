PYTHON ?= python3
XELATEX ?= xelatex

.PHONY: all test experiment figures paper
.NOTPARALLEL:

# Preserve stage order, including when the caller passes -j.
all: test experiment figures paper

test:
	$(PYTHON) experiments/validate.py

experiment:
	$(PYTHON) experiments/run_experiments.py

figures:
	$(PYTHON) experiments/make_figures.py

# Figures are shipped and may be regenerated with `make figures`.
paper:
	cd paper && $(XELATEX) -interaction=nonstopmode -halt-on-error canopybridge.tex
	cd paper && $(XELATEX) -interaction=nonstopmode -halt-on-error canopybridge.tex
