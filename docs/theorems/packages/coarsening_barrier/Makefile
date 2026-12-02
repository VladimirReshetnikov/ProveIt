.PHONY: all checks pdf clean
all: checks pdf
checks:
	python3 checks.py > checks.txt
	python3 construct.py --d 3 --k 2 --r 3 > example.json
pdf:
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
clean:
	rm -f paper.aux paper.log paper.out paper.fls paper.fdb_latexmk
