.PHONY: test experiments figures paper clean

test:
	python3 -m unittest discover -s tests -v

experiments:
	python3 scripts/run_experiments.py

figures:
	python3 scripts/make_figures.py

paper:
	python3 scripts/build_paper.py

clean:
	rm -f paper/*.aux paper/*.log paper/*.out paper/*.toc
