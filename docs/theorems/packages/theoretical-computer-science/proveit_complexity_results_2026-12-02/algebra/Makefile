PYTHON ?= python3

.PHONY: all figures verify profile latexmk clean
all: paper.pdf verify profile

figures:
	$(PYTHON) code/make_figures.py

paper.pdf: paper.tex inversion.tex figures
	tectonic --keep-logs paper.tex

latexmk: figures
	latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex

verify:
	$(PYTHON) code/verify.py --output verification/results.json

profile:
	$(PYTHON) code/profile.py --output verification/profile_examples.json

clean:
	latexmk -c paper.tex
