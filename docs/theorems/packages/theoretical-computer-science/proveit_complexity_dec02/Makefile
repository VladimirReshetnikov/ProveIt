.PHONY: pdf verify check clean
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
verify:
	python3 verify.py
check:
	sha256sum -c SHA256SUMS
clean:
	rm -f paper.aux paper.log paper.out
