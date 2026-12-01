# The three-to-four transition for common divisor exponents

Research packet, 1 December 2026. `paper.pdf` is the compiled human-readable proof; `paper.tex` is its complete source. Build with `latexmk -pdf paper.tex` (or twice with `pdflatex paper.tex`). No nonstandard fonts or external figures are required.

## Main result

For independent Poisson–Dirichlet partitions of parameter 1, the intersection of their binary subsum sets has almost surely Hausdorff dimension `max(1-k*(1-log(2)),0)`. For k=2 and k=3 that dimension occurs in every neighborhood of each shared endpoint, and for k>=4 the intersection consists exactly of 0 and 1. A mixed-parameter extension has dimension excess `sum(min(1,theta_i*log(2)))-(k-1)`. There is also an interior approximate packing bound. The critical zero-codimension case is not decided beyond zero Hausdorff dimension.

## Proof dependency graph

- Geometric proof: independent Beta(1,theta) stick-breaking -> SLLN and conditional first-disagreement energy -> individual dimensions -> first-stick transversality with conditional Borel–Cantelli (upper bound) -> classical generic affine slicing plus exponential renewal and a Poisson tail zero-one law (lower bound).
- Arithmetic transfer: OpenAI Math family 011 (prime predecessors) -> full partition weak convergence in l1 -> Hausdorff convergence of divisor supports -> strict/open and closed-event Portmanteau arguments. For consecutive integers, ProveIt `divisor_phase_transition` supplies joint partition convergence; `marked_joint_pd_proof` additionally supplies independent residue marks. The article specifies the exact premise and limit order for each conclusion.
- All source claims are taken as correct as requested; the geometric proof does not rely on them. The article does not claim to independently verify the arithmetic inputs. The Anthropic and AxiomMath catalogues were examined, but their theorems are not needed for this result.

## Sources and scope

The article records Git blob hashes and direct links to the inspected source statements. A targeted literature check found important related work by Pemantle–Peres–Rivin and Eberhard–Ford–Green on the analogous discrete three-versus-four phenomenon in random permutations. We do not claim that threshold itself is new, or that the continuum result settles exact discrete equalities. The distinct contributions here are the exact continuum dimensions including the fixed endpoint neighborhoods, the mixed-parameter extension, and the transfer to prime predecessors and consecutive integers. Definitive literature priority has not been established. The human-readable proof is not a Lean formalization. The arithmetic lower bounds do not specify an explicit rate in the sampling cutoff; no three-consecutive-integer independence assumption is made.

## Reproducible finite-prefix demonstration

Run `python3 finite_prefix_demo.py` (standard library only). The recorded output is `finite_prefix_output.txt`. The program exhaustively tests its bitset implementation against small brute-force cases, then illustrates inner/outer grid masks for four rational stick prefixes. Each mask is rigorously valid for any nonnegative continuation of that prefix with the specified remaining mass. The sampled rational prefixes are discretized examples, not exact continuous GEM samples. Counts are grid locations, not Hausdorff dimensions, and the experiment is not a proof of the probabilistic theorem.
