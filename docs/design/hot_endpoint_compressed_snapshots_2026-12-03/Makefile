.PHONY: pdf check clean
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
check:
	python3 verify.py > verification.tmp.json
	cmp verification.tmp.json verification.json
	rm verification.tmp.json
clean:
	rm -f paper.aux paper.log paper.out verification.tmp.json
