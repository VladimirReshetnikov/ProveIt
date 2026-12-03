.PHONY: all test graph clean
all: paper.pdf test graph
paper.pdf: paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
test:
	python3 verify.py
graph:
	python3 export_graph.py 2 > example_n2.json
clean:
	rm -f paper.aux paper.log paper.out paper.toc
