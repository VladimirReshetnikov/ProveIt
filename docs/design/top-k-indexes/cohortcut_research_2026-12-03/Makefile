PYTHON ?= python3
TEX_ENGINE ?= auto

.PHONY: paper verify probes figures reproduce clean

paper:
	$(PYTHON) code/build_paper.py --engine $(TEX_ENGINE)

verify:
	$(PYTHON) code/verify.py
	$(PYTHON) code/verify_optimized_cutoff.py

probes:
	$(PYTHON) code/probes.py

figures:
	$(PYTHON) code/make_figures.py
	$(PYTHON) code/write_summary.py

reproduce: verify probes figures paper

clean:
	rm -f paper/cohortcut.aux paper/cohortcut.log paper/cohortcut.out
