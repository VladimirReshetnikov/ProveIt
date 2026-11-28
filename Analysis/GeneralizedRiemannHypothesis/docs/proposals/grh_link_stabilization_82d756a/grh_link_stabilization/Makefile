.PHONY: pdf checks sources clean

pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex

checks:
	python3 checks/check_stabilized_jacobi.py

sources:
	python3 checks/check_sources.py "$(PROVEIT)"

clean:
	latexmk -c report.tex
