.PHONY: all pdf test exponents clean
all: pdf test exponents
pdf:
	pdflatex -halt-on-error -interaction=nonstopmode manuscript.tex
	pdflatex -halt-on-error -interaction=nonstopmode manuscript.tex
test:
	python3 test_reference.py
exponents:
	python3 exponents.py
clean:
	rm -f manuscript.aux manuscript.log manuscript.out
