.PHONY: all pdf checks clean

all: pdf checks

pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex

checks:
	python3 code/verify_spectral_lift.py
	python3 code/verify_rational_localization.py
	python3 code/one_query_reference.py

clean:
	latexmk -c paper.tex
