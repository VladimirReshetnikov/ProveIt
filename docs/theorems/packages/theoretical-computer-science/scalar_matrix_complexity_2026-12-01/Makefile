.PHONY: all check figure pdf clean
all: check figure pdf
check:
	python3 code/verify.py
figure:
	python3 code/make_figure.py
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
clean:
	rm -f paper.aux paper.log paper.out
