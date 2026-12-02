.PHONY: all pdf verify
all: verify pdf
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python3 verify.py > verification.json
	cat verification.json
