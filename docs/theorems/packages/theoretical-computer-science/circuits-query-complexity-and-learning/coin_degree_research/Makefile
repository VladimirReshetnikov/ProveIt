.PHONY: all check clean
all: check coin_degree.pdf
check:
	python3 check_identities.py
coin_degree.pdf: coin_degree.tex
	pdflatex -interaction=nonstopmode -halt-on-error coin_degree.tex
	pdflatex -interaction=nonstopmode -halt-on-error coin_degree.tex
clean:
	rm -f coin_degree.aux coin_degree.log coin_degree.out coin_degree.pdf
