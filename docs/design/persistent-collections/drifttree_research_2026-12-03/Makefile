.PHONY: test example experiments figures paper clean

test:
	python3 src/test_drifttree.py

example:
	python3 src/example.py

experiments:
	python3 src/experiments.py --output results

figures:
	python3 src/make_figures.py

paper:
	cd paper && tectonic drifttree.tex

clean:
	python3 -c "from pathlib import Path; [p.unlink() for p in Path('paper').iterdir() if p.suffix in {'.aux','.log','.out','.toc','.synctex.gz'}]"
