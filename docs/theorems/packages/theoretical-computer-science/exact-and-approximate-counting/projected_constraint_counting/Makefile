.PHONY: all verify clean
all: paper.pdf verify
paper.pdf: paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python3 verify.py > verification.txt
	cat verification.txt
clean:
	rm -f paper.aux paper.log paper.out
