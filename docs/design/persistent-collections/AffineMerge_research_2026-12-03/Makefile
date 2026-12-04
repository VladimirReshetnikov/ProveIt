.PHONY: all test benchmark figures pdf clean

all: test figures pdf

test:
	python3 -m unittest discover -s tests -v

benchmark:
	python3 benchmarks.py

figures:
	python3 make_figures.py

pdf:
	@if command -v tectonic >/dev/null 2>&1; then \
		tectonic -X compile paper.tex --keep-logs --keep-intermediates; \
	else \
		latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex; \
	fi

clean:
	rm -f paper.aux paper.log paper.out paper.toc paper.fdb_latexmk paper.fls
