.PHONY: all verify clean
all: paper.pdf verify

paper.pdf: paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	pdflatex -interaction=nonstopmode -halt-on-error paper.tex

verify:
	python verify.py > verification.json
	python verify_inference.py > inference_verification.json

clean:
	rm -f paper.aux paper.log paper.out paper.toc
