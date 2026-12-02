.PHONY: pdf verify integration
pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python -u verify.py --test
integration:
	python -u verify.py --test --integration
