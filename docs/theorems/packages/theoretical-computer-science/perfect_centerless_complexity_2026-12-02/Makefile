.PHONY: all pdf check clean
all: check pdf
pdf:
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
check:
	python3 verify.py
clean:
	rm -f paper.aux paper.log paper.out
