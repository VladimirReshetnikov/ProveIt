.PHONY: pdf verify example
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python3 code/verify.py > verification.json
example:
	python3 code/approximate.py code/example.json > approximation_example.json
