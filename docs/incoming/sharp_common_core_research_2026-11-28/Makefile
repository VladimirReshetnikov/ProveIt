.PHONY: pdf verify clean

pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error sharp_common_core.tex

verify:
	python3 code/verify.py

clean:
	latexmk -c sharp_common_core.tex
