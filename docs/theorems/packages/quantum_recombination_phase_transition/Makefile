.PHONY: all verify exact figures pdf clean

all: verify figures pdf

exact:
	python3 code/verify_entanglement.py --exact-only
	python3 code/gme_three_qubit_certificate.py > results/gme_three_qubit_certificate.json

verify:
	python3 code/verify_entanglement.py
	python3 code/gme_three_qubit_certificate.py > results/gme_three_qubit_certificate.json
	python3 code/entropy_checks.py --output results/entropy_checks.json

figures:
	python3 code/create_figures.py

pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex

clean:
	rm -f paper.aux paper.log paper.out paper.toc paper.fls paper.fdb_latexmk
