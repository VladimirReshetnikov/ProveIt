PYTHON ?= python3
PDFLATEX ?= pdflatex
TECTONIC ?= tectonic
MAX_POWER ?= 15

# These steps consume one another's generated files.  Keep reproduction ordered
# even if a caller supplies make -j.
.NOTPARALLEL:
.PHONY: all reproduce example test counts charts paper

all: reproduce

reproduce: example test counts charts paper

example:
	$(PYTHON) src/example.py

test:
	$(PYTHON) tests/test_clampindex.py --json results/validation.json

counts:
	$(PYTHON) experiments/work_counts.py --output results --max-power $(MAX_POWER)

charts:
	$(PYTHON) experiments/plot_results.py

paper:
	@if command -v $(TECTONIC) >/dev/null 2>&1; then \
	  cd paper && $(TECTONIC) clampindex.tex; \
	else \
	  cd paper && $(PDFLATEX) -interaction=nonstopmode -halt-on-error clampindex.tex && \
	  $(PDFLATEX) -interaction=nonstopmode -halt-on-error clampindex.tex; \
	fi
