.PHONY: all pdf test
all: test pdf
test:
	python3 verify.py > test_log.txt
	cat test_log.txt
	python3 check_exponents.py > exponent_log.txt
	cat exponent_log.txt
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
