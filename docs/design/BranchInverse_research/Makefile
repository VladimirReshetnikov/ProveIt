.PHONY: all paper test
all: paper test
paper:
	latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
test:
	python3 verify.py
