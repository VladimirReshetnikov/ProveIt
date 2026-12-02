.PHONY: all pdf test clean
all: pdf test
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error main.tex
	pdflatex -interaction=nonstopmode -halt-on-error main.tex
	pdflatex -interaction=nonstopmode -halt-on-error main.tex
test:
	python3 test_reference.py
clean:
	rm -f main.aux main.log main.out main.toc
