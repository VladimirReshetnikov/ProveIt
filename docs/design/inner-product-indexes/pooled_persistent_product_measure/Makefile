.PHONY: all test pdf clean
all: test pdf
test:
	python3 verify.py
pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
clean:
	latexmk -c paper.tex
	rm -rf __pycache__
