.PHONY: all pdf test clean
all: test pdf
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
test:
	python3 verify.py
clean:
	rm -f paper.aux paper.log paper.out build.log
