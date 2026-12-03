.PHONY: all check clean
all: check paper.pdf
check:
	python3 verify.py > verification.json
	python3 verify_census.py > census-verification.json
paper.pdf: paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
clean:
	rm -f paper.aux paper.log paper.out
