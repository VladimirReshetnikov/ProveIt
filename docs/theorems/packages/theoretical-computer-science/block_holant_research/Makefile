.PHONY: pdf verify clean
pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python3 code/verify.py
clean:
	latexmk -c paper.tex
