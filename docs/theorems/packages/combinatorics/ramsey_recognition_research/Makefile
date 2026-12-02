.PHONY: all verify clean
all: paper.pdf verify
paper.pdf: paper.tex
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
verify:
	python3 verify.py
clean:
	rm -f paper.aux paper.log paper.out
