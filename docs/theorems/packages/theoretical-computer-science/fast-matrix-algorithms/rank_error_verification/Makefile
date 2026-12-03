.PHONY: pdf verify figure clean
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python3 code/verify.py
figure:
	python3 code/figure.py
clean:
	rm -f paper.aux paper.log paper.out
