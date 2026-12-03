.PHONY: all pdf check clean
all: pdf check
pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
check:
	python check.py
clean:
	latexmk -c paper.tex
