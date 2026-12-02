.PHONY: all verify clean

all: gaussian_moment_hierarchy.pdf

gaussian_moment_hierarchy.pdf: gaussian_moment_hierarchy.tex
	pdflatex -interaction=nonstopmode -halt-on-error gaussian_moment_hierarchy.tex
	pdflatex -interaction=nonstopmode -halt-on-error gaussian_moment_hierarchy.tex
	pdflatex -interaction=nonstopmode -halt-on-error gaussian_moment_hierarchy.tex

verify:
	python3 verification/verify_exact.py

clean:
	rm -f gaussian_moment_hierarchy.aux gaussian_moment_hierarchy.log gaussian_moment_hierarchy.out gaussian_moment_hierarchy.toc
