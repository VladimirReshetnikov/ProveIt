.PHONY: all check clean
all: paper.pdf check
paper.pdf: paper.tex
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
check:
	python3 verify.py
clean:
	rm -f paper.aux paper.log paper.out
