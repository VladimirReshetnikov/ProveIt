.PHONY: all paper check clean

all: paper

paper:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex

check:
	python3 test_reference_reduction.py
	python3 test_quantum.py
	python3 test_fixed_field.py

clean:
	rm -f paper.aux paper.log paper.out
