.PHONY: all pdf verify clean
all: pdf verify
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python3 verify.py | tee verification.txt
clean:
	rm -f paper.aux paper.log paper.out
