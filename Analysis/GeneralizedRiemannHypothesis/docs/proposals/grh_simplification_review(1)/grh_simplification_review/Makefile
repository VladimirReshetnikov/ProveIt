PDFLATEX ?= pdflatex

.PHONY: all check clean
all: report.pdf

report.pdf: report.tex
	$(PDFLATEX) -interaction=nonstopmode -halt-on-error report.tex
	$(PDFLATEX) -interaction=nonstopmode -halt-on-error report.tex

check:
	python3 scripts/check_examples.py

clean:
	rm -f report.aux report.log report.out report.toc
