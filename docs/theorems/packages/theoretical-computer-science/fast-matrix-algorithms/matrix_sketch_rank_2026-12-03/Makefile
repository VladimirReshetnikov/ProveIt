.PHONY: all pdf verify clean
all: verify pdf
pdf:
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
verify:
	python3 verify.py > verification.json
clean:
	rm -f paper.aux paper.log paper.out
