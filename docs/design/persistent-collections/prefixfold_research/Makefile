PYTHON ?= python3

.PHONY: all test independent-review benchmark paper sanitize package clean
all: test independent-review benchmark paper

test:
	$(MAKE) -C cpp test
	$(PYTHON) python/test_prefixfold.py results/python_tests.json

independent-review:
	$(PYTHON) review/independent_python_audit.py

benchmark:
	$(MAKE) -C cpp benchmark
	$(PYTHON) scripts/make_figures.py

paper:
	bash scripts/build_paper.sh

sanitize:
	$(MAKE) -C cpp sanitize

package:
	$(PYTHON) scripts/package.py

clean:
	$(MAKE) -C cpp clean

