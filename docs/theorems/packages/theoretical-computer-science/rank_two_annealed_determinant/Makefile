.PHONY: all pdf check clean
all: pdf check
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
check:
	python3 verify.py > verification.json
	cat verification.json
clean:
	rm -f paper.aux paper.log paper.out
