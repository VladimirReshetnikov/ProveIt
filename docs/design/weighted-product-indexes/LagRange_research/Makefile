.PHONY: all check pdf
all: check pdf
check:
	python3 verify.py | diff -u verification.json -
	python3 verify_masks.py | diff -u verification_masks.json -
	python3 check_exponents.py | diff -u exponents.txt -
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
