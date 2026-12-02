.PHONY: all check clean

all: paper.pdf

paper.pdf: paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex

check:
	python3 checks/verify_allocation.py

clean:
	rm -f paper.aux paper.log paper.out paper.toc paper.fls paper.fdb_latexmk
