.PHONY: all figures paper check clean

all: figures paper check

figures:
	python3 code/make_figures.py

paper:
	tectonic paper.tex

check:
	python3 code/check_graph_boundary.py

clean:
	rm -f paper.aux paper.log paper.out
