LATEX ?= pdflatex
PYTHON ?= python3

.PHONY: all pdf verify figures

all: pdf

pdf:
	$(LATEX) -no-shell-escape -interaction=nonstopmode -halt-on-error critical_stick_intersections.tex
	$(LATEX) -no-shell-escape -interaction=nonstopmode -halt-on-error critical_stick_intersections.tex
	$(LATEX) -no-shell-escape -interaction=nonstopmode -halt-on-error critical_stick_intersections.tex

verify:
	$(PYTHON) code/check_algebra.py
	$(PYTHON) code/verify_ewens.py --trials 2000

figures:
	$(PYTHON) code/make_figures.py
