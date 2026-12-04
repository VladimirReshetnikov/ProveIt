# Exact transport after sparse changes on cactus networks

Start with **paper.pdf**. Its editable source is **paper.tex**. The main index answers exact earth mover’s cost queries on an undirected, uncapacitated network with positive lengths, a fixed topology, and a possibly dense baseline. Every edge belongs to at most one simple cycle. A scenario changes the balances at a few vertices and may request the flow on selected edges.

## Reproduce the six-site example

From the extracted archive directory, use Python 3.10 or later.

```python
from cactus_transport.transport import CactusTransport

edges = [(i, (i+1) % 6, 1) for i in range(6)]
balances = [-7, 2, 3, -4, 3, 3]
index = CactusTransport(6, edges, balances)
assert index.baseline_cost == 13
assert index.query({0: 2, 3: -2}) == 11
scenario = index.solve({0: 2, 3: -2})
flows = [scenario.edge_flow(i) for i in range(len(edges))]
assert sum(abs(f) for f in flows) == scenario.cost == 11
assert [f - flows[i-1] for i, f in enumerate(flows)] == [-5, 2, 3, -6, 3, 3]
```

Vertices and edge indices start at zero. Positive balance means net supply. Edge flow is positive in the direction from the first input endpoint to the second. A query accepts a dictionary or an iterable of (vertex, signed change) records, including repeated sites. Each query is balanced and independent. A retained scenario shares the immutable index and can be read after other scenarios are created.

## Implementation

| File | Purpose |
| --- | --- |
| cactus_transport/transport.py | Graph decomposition, heavy-path profiles, sparse perturbations, optimal flow readout and the online rebuilding wrapper |
| cactus_transport/cycle.py | Shifted weighted median using persistent prefix trees, and compilation of a two-port cost profile |
| cactus_transport/sp_profiles.py | Exact compilation of two-terminal series-parallel subnetworks with fixed internal supplies |
| cactus_transport/verifier.py | Independent residual min-cost-flow solver and reproducible scenario comparisons |
| cactus_transport/test_*.py | Exhaustive cycle profiles, dense regional interventions, subnetwork replacements and complete flow witnesses |
| cactus_transport/benchmark.py and benchmark_trials.py | Seeded comparison with dense linear-time methods on a cycle and a triangle chain |
| measurements/ | Per-run observations, medians, settings and checksums |
| figures/ | Worked-example figure and its generating script |
| verification.txt | Results of executing the checks in the release |

`RebuildingTransport(n, edges, balances).transfer(source, sink, amount)` applies a permanent transfer and returns the updated cost. Its `current_cost` attribute is a constant-time read. The synchronous Python rebuild has the paper’s amortized bound. The corollary “An online cost index” describes how to schedule rebuilds for the worst-case guarantee.

The reference uses unlimited-precision integers and Python dictionaries. The paper gives operation counts for exact arithmetic, including deterministic indexing by arrays, sorting and ordered maps. The dense named-scenario corollary imports AF-F14. The executable portfolio test verifies its reduction, and uses a direct dot product as its numerical backend.

## Reproduction commands

```sh
python -m unittest discover -s cactus_transport -t . -v
python -m cactus_transport.verifier
python -m cactus_transport.benchmark_trials my_measurements 3
tectonic paper.tex
```

The index and correctness tests use the Python standard library. NumPy enables the optional vectorized benchmark column. Building the PDF requires Tectonic with its standard bundle, or an ordinary LaTeX installation with AMS packages, geometry, graphicx, booktabs, xcolor and hyperref. With pdfLaTeX run `pdflatex paper.tex` twice. The vector figure is included. Regeneration with `python figures/make_ring.py` requires Matplotlib. Repeating the timings writes new CSV files. Absolute wall-clock times depend on the machine and load.

## Provenance

The paper links the inspected ProveIt materials at commit e460e19d2be0231a22b9fac89f8d35ca258bc412. The sparse index and the series-parallel compiler are unconditional. The final catalog bound uses Corollary 26 of Alman and Vassilevska Williams under the size and integer-magnitude assumptions in the paper. The demonstrated improvement concerns repeated exact sparse changes versus a fresh linear-time solve on the common graph class. The literature comparison establishes that specific improvement and leaves broader priority open.
