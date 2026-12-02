.PHONY: all paper checks clean

all: checks paper

paper:
	latexmk -pdf -interaction=nonstopmode -halt-on-error minimax_bosonic_networks.tex

checks:
	python3 code/verify_scalar_results.py
	python3 code/verify_quantum_examples.py

clean:
	latexmk -c minimax_bosonic_networks.tex
