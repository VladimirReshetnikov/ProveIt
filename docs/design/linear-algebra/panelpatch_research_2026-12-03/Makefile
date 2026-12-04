PYTHON ?= python3

.PHONY: all verify paper clean
all: verify paper

verify:
	$(PYTHON) code/verify.py
	$(PYTHON) code/check_exponents.py

paper:
	@if command -v tectonic >/dev/null 2>&1; then \
		tectonic --keep-logs paper.tex; \
	else \
		latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex; \
	fi

clean:
	rm -f paper.aux paper.log paper.out paper.fdb_latexmk paper.fls paper.synctex.gz
