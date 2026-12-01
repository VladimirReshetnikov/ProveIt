.PHONY: all check clean
all: paper.pdf
paper.pdf: paper.tex
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
check:
	python3 -u construction.py --test
clean:
	rm -f paper.aux paper.log paper.out
