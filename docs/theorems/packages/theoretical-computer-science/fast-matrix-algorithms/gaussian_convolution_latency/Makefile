.PHONY: pdf verify clean
pdf:
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
verify:
	python3 code/verify.py --output verification/results.json
clean:
	rm -f paper.aux paper.log paper.out
