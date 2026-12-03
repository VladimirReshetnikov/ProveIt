.PHONY: all test clean
all: paper.pdf test
paper.pdf: paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
test:
	python3 verify.py
	python3 exponents.py
clean:
	rm -f paper.aux paper.log paper.out
