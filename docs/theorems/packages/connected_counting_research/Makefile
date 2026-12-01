.PHONY: pdf verify clean
pdf:
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
	pdflatex -halt-on-error -interaction=nonstopmode paper.tex
verify:
	python3 verify.py
clean:
	rm -f paper.aux paper.log paper.out paper.toc build.log
	rm -rf __pycache__
