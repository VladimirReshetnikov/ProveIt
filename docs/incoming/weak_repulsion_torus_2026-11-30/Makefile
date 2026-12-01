.PHONY: all certificate diagnostics figures paper clean

all: certificate diagnostics figures paper

certificate:
	python3 code/certify_constants.py --output data/constants_certificate.json

diagnostics:
	python3 code/check_fourier.py --output data/fourier_check.json

figures:
	python3 code/make_figures.py

paper:
	latexmk -pdf -interaction=nonstopmode -halt-on-error weak_repulsion_torus.tex

clean:
	latexmk -c weak_repulsion_torus.tex

