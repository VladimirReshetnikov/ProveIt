.PHONY: all check clean
all: check paper.pdf
check:
	python3 checks.py > checks.txt
paper.pdf: paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
clean:
	rm -f paper.aux paper.log paper.out paper.pdf
