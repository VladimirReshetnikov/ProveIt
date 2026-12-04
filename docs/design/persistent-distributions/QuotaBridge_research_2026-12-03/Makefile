.PHONY: test experiments figures paper

test:
	python3 -m unittest discover -s code -p test_quota_bridge.py -v
	python3 code/verify_exact.py
	python3 code/verify_hierarchical.py

experiments:
	python3 code/operation_counts.py --output results/operation_counts.csv

figures:
	python3 code/make_figures.py

paper:
	cd paper && tectonic -X compile quota_bridge.tex
