PYTHON ?= python3
LATEX ?= pdflatex

.PHONY: pdf verify figure clean

pdf:
	$(LATEX) -interaction=nonstopmode -halt-on-error article.tex
	$(LATEX) -interaction=nonstopmode -halt-on-error article.tex

verify:
	$(PYTHON) code/verify.py

figure:
	$(PYTHON) code/make_figure.py

clean:
	rm -f article.aux article.log article.out article.toc
