.PHONY: all pdf check plot clean
all: check pdf
pdf:
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
check:
	python3 exponents.py
	python3 verify.py
plot:
	python3 exponents.py --plot
clean:
	rm -f paper.aux paper.log paper.out
