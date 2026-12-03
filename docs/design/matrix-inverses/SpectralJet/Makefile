.PHONY: paper verify
paper:
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
verify:
	python3 verify.py
	python3 verify_nb.py
	python3 verify_weighted_nb.py
	python3 exponents.py
