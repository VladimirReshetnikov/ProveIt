.PHONY: all pdf verify clean
all: verify pdf
verify:
	python3 verify.py > verification.json
	cat verification.json
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
clean:
	rm -f paper.aux paper.log paper.out
