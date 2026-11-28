.PHONY: all pdf checks clean
all: pdf checks
pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error grh_simplification.tex
checks:
	python3 checks/verify_heisenberg.py --out checks/heisenberg_results.json
	python3 checks/verify_neighbour.py --out checks/neighbour_results.json
clean:
	latexmk -c grh_simplification.tex
