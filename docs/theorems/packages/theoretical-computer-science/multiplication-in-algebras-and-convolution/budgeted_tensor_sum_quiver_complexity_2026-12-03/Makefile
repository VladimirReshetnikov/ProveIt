.PHONY: pdf verify example
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python3 verify.py
example:
	python3 budget_solver.py example_budget.json
