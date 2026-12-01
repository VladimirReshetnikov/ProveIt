.PHONY: all verify clean
all:
	pdflatex -interaction=nonstopmode -halt-on-error frobenius_moments.tex
	pdflatex -interaction=nonstopmode -halt-on-error frobenius_moments.tex
verify:
	python3 check_moments.py > verification.log
	cat verification.log
clean:
	rm -f frobenius_moments.aux frobenius_moments.log frobenius_moments.out
