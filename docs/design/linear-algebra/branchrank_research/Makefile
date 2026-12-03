.PHONY: paper test clean
paper:
	latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex

test:
	python3 verify.py

clean:
	latexmk -c paper.tex
