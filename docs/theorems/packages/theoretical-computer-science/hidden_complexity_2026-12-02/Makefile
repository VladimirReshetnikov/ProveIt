PYTHON ?= python3

.PHONY: all verify figures paper clean
all: verify paper

verify:
	mkdir -p outputs
	$(PYTHON) code/verify_star_conversion.py --out-dir outputs
	$(PYTHON) code/verify_star_independent.py > outputs/star_independent_verification.json
	$(PYTHON) code/verify_hidden_returns.py > outputs/hidden_returns.json
	$(PYTHON) code/verify_twisted_xor.py > outputs/twisted_convolution.json

figures:
	$(PYTHON) code/make_figures.py

paper: figures
	pdflatex -interaction=nonstopmode -halt-on-error report.tex
	pdflatex -interaction=nonstopmode -halt-on-error report.tex

clean:
	rm -f report.aux report.log report.out report.toc
