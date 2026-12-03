.PHONY: all pdf verify clean
all: verify pdf
pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python3 verify.py
	python3 verify_hierarchy.py
clean:
	latexmk -c paper.tex
	rm -rf __pycache__
