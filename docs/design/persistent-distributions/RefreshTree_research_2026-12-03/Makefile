.PHONY: test benchmark paper demo

test:
	python3 -m unittest discover -s code -p 'test_*.py' -v

benchmark:
	python3 code/benchmark.py

demo:
	python3 code/demo.py

paper:
	cd paper && tectonic -X compile refreshtree.tex
