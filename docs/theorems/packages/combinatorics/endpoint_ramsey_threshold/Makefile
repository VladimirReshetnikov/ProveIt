.PHONY: all check clean
all: paper.pdf check
paper.pdf: paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
check:
	python3 verify.py > verification.txt
	cat verification.txt
clean:
	rm -f paper.aux paper.log paper.out
