.PHONY: pdf verify clean
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python3 verify.py
	python3 estimate.py
clean:
	rm -f paper.aux paper.log paper.out
