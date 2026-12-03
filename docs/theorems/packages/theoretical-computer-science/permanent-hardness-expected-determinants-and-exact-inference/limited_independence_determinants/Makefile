.PHONY: all pdf check clean
all: check pdf
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
check:
	python3 verify.py
clean:
	rm -f paper.aux paper.log paper.out
