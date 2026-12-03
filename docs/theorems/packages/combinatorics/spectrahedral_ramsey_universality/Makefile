.PHONY: all verify example clean
all: paper.pdf
paper.pdf: paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python3 verify.py
example:
	python3 realize.py example_elliptope.json --normalize -o reproduced.json
	cmp normalized_elliptope.json reproduced.json
clean:
	rm -f paper.aux paper.log paper.out reproduced.json
