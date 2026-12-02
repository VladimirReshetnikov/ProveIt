all: matrix_current_continuum.pdf

figures/continuum_transition.pdf: verification/make_figure.py verification/verify_currents.py
	python3 verification/make_figure.py

matrix_current_continuum.pdf: matrix_current_continuum.tex figures/continuum_transition.pdf
	latexmk -pdf -interaction=nonstopmode -halt-on-error matrix_current_continuum.tex

verify:
	python3 verification/verify_currents.py

clean:
	latexmk -c matrix_current_continuum.tex
