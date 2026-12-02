.PHONY: all checks figures clean

all: figures
	latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex

checks:
	python3 code/reproduce.py --no-figures

figures:
	python3 code/reproduce.py

clean:
	latexmk -c paper.tex
