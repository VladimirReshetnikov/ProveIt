.PHONY: all checks clean

PDFLATEX ?= pdflatex

all: report.pdf

report.pdf: report.tex
	$(PDFLATEX) -interaction=nonstopmode -halt-on-error report.tex
	$(PDFLATEX) -interaction=nonstopmode -halt-on-error report.tex

checks:
	python3 checks/check_exponents.py

clean:
	rm -f report.aux report.log report.out report.toc
