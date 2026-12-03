.PHONY: all test certificate pdf clean
all: test certificate pdf
test:
	python3 verify.py
certificate:
	python3 certificate.py
pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
clean:
	latexmk -c paper.tex
