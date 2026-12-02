PYTHON ?= python3
TECTONIC ?= tectonic
PAPERS = research_overview quantum_degree_removal scalar_coefficients local_algebras

.PHONY: all pdfs verify
all: pdfs verify

pdfs:
	@for paper in $(PAPERS); do (cd papers && $(TECTONIC) "$$paper.tex") || exit $$?; done

verify:
	$(PYTHON) code/verify_all.py

