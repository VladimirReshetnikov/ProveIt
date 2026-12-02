.PHONY: all pdf pdf-tectonic verify figures clean

all: pdf verify

pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex

pdf-tectonic:
	tectonic paper.tex --keep-logs

verify:
	python3 code/verify.py
	python3 code/verify_distribution.py > verification/distribution.json

figures:
	python3 code/make_figure.py

clean:
	rm -f paper.aux paper.log paper.out paper.toc paper.fdb_latexmk paper.fls
