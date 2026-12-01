PDFLATEX ?= pdflatex
PAPERS = robust_arithmetic_lower_bounds nonabelian_spin_current

.PHONY: all papers checks clean
all: checks papers

papers:
	@for paper in $(PAPERS); do \
	  for pass in 1 2 3; do \
	    $(PDFLATEX) -no-shell-escape -interaction=nonstopmode -halt-on-error $$paper.tex || exit 1; \
	  done; \
	done

checks:
	python3 verify_rational_jets.py
	python3 verification_spin_current.py

clean:
	rm -f $(foreach paper,$(PAPERS),$(paper).aux $(paper).log $(paper).out $(paper).toc)
