.PHONY: pdf verify figure clean
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python3 verify.py
figure:
	python3 make_figure.py
clean:
	rm -f paper.aux paper.log paper.out
