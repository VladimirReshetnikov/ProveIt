.PHONY: all check clean
all: check
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
check:
	python3 checks.py
clean:
	rm -f paper.aux paper.log paper.out
