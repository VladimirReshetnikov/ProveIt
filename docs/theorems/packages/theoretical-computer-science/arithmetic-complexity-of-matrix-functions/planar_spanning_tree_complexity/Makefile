.PHONY: pdf verify
pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python3 verify.py
