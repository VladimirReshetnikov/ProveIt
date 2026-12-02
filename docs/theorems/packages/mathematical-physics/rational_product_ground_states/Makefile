.PHONY: all pdf check clean
all: pdf check
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
check:
	python verify.py
clean:
	rm -f paper.aux paper.log paper.out
