.PHONY: all test clean
all: paper.pdf test
paper.pdf: paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
test:
	python3 verify.py > verification.txt
	cat verification.txt
clean:
	rm -f paper.aux paper.log paper.out
