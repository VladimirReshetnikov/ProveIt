PYTHON ?= python3

.PHONY: all verify figure paper clean
all: verify paper

verify:
	$(PYTHON) code/verify_exponents.py
	$(PYTHON) code/verify_psd.py
	$(PYTHON) code/verify_graph.py

figure:
	$(PYTHON) code/make_figure.py

paper: paper.tex figures/nullity_tradeoff.pdf
	$(PYTHON) code/build_paper.py

clean:
	$(PYTHON) -c "from pathlib import Path; [p.unlink() for s in ('aux','out','toc','log','fls','fdb_latexmk','xdv') for p in Path('.').glob('paper.'+s)]"
