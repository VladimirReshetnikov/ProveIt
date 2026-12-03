.PHONY: all verify pdf clean
all: verify pdf
verify:
	python3 verify.py > verification.txt
	cat verification.txt
	python3 exponents.py > exponents.txt
	cat exponents.txt
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
clean:
	rm -f paper.aux paper.log paper.out
