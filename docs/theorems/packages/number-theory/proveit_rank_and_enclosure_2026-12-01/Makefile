PYTHON ?= python3
LATEX ?= pdflatex
LATEXFLAGS ?= -interaction=nonstopmode -halt-on-error

.PHONY: all papers verify clean
all: papers

papers:
	cd papers && $(LATEX) $(LATEXFLAGS) sharp_modulus.tex
	cd papers && $(LATEX) $(LATEXFLAGS) sharp_modulus.tex
	cd papers && $(LATEX) $(LATEXFLAGS) rank_spectrum.tex
	cd papers && $(LATEX) $(LATEXFLAGS) rank_spectrum.tex

verify:
	$(PYTHON) code/verify_ranks.py
	$(PYTHON) code/verify_rank_histogram.py
	$(PYTHON) code/verify_enclosure.py

clean:
	$(PYTHON) -c "from pathlib import Path; [p.unlink() for p in Path('papers').iterdir() if p.suffix in {'.aux','.log','.out','.toc'}]"
