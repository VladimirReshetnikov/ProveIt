PYTHON ?= python3

.PHONY: all test benchmark figures paper clean

all:
	$(MAKE) test
	$(MAKE) benchmark
	$(MAKE) figures
	$(MAKE) paper

test:
	$(PYTHON) code/test_contextdelta.py --output results/validation.json

benchmark:
	$(PYTHON) code/benchmark_contextdelta.py --output-dir results

figures:
	$(PYTHON) scripts/make_report.py

paper:
	cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error contextdelta.tex

clean:
	cd paper && latexmk -c contextdelta.tex
