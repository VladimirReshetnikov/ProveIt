.PHONY: all check clean
all: paper.pdf check
paper.pdf: paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
check:
	python3 verify_exponents.py
	python3 test_orbitrope.py
clean:
	rm -f paper.aux paper.log paper.out
