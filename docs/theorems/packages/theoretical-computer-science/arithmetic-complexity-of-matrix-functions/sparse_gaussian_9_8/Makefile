PYTHON ?= python3

.PHONY: paper verify figures clean

paper:
	$(PYTHON) code/build_pdf.py

verify:
	$(PYTHON) code/verify_separators.py
	$(PYTHON) code/verify_transfer.py

figures:
	$(PYTHON) code/make_figures.py

clean:
	latexmk -c paper.tex
