.PHONY: all verify clean
all: paper.pdf
paper.pdf: paper.tex
	latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python3 verify.py
clean:
	latexmk -c paper.tex
	rm -rf __pycache__
