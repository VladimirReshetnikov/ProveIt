.PHONY: all verify figures pdf clean
all: verify figures pdf
verify:
	python3 code/verify.py
figures:
	python3 code/make_figures.py
pdf: figures
	python3 code/build_pdf.py
clean:
	latexmk -c paper.tex
