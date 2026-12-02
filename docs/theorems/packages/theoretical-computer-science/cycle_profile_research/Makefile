.PHONY: pdf test check
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex

test:
	python3 verify.py

check:
	sha256sum -c SHA256SUMS
