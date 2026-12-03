.PHONY: all test clean
all:
	latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
test:
	python3 verify.py
	python3 exponents.py
clean:
	latexmk -c paper.tex
