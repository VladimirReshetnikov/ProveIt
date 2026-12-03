.PHONY: verify
verify:
	python3 verify.py
paper.pdf: paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
