.PHONY: paper verify clean

paper:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex

verify:
	python3 code/verify_exact.py

clean:
	rm -f paper.aux paper.log paper.out paper.toc paper.fls paper.fdb_latexmk
