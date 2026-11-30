# Translating Dirichlet GRH into intuitionistic primitive recursive arithmetic

Open **report.pdf** for the mathematical arguments. The report works at ProveIt revision `ccf0d9a5882726d5aa249585711ced3ee9b2c26b` and extends its four translation addenda. The closed target is `Prf PRAAx [] RiemannIPRA.GRH`. Its derivation remains open.

## Contents

| Location | Result |
| --- | --- |
| `report.tex` and section sources | Complete manuscript, with source permalinks and a ledger against the original obligations |
| `native/` | Eight new Lean modules on the arithmetic packet. Includes a two-way object proof for the ordinary-RH specialization and the ordinary prime-power product |
| `filter/` | Five object derivations for the geometric sum in the proof of the first-layer factor count |
| `field/` | Proper-divisor exclusion for the literal primality program and proofs obtaining inverses from Euclidean data at a prime |
| `finite/` | Object proofs for signed cuts, Lean proofs for a dyadic sign grid, and a rational small-value extractor for the original disk checker |
| `witness/` | Two explicit primitive recursive search terms, seven checked object rules, and the upstream disk symbol, serializer, and evaluator |
| `integration/` | Replay of the unmodified original negative-translation receiver in ProveIt's root Lake project, with its original imports, followed by replays of the arithmetic, geometric-filter, prime-field and witness theorems against ProveIt’s original definitions |
| `checks/` | Exact arithmetic tests for the field trace, orbit cutoff, Selmer lengths, determinant prices, and universal polynomial bounds for the witness clocks |
| `provenance/` | Git source manifest, analytic module import graph, declaration anchors, and independent source verifier |

In the root-project integration the original Euclidean and Fermat rules supply the field inputs. At a tested prime the literal first-layer root count for degree $m$ equals the count for $\gcd(m,p-1)$. The remaining first-layer step is to derive the cardinality of the latter count at general divisor degree in the object calculus.

The analytic portion derives a truncation bound for the marked Poincaré kernel. For an algebraically marked filling it reduces Bessel normalization to one graph integral with an explicit rational lower bound. The weak derivations of the stationary period estimates, coefficient evaluators and global quantitative bounds remain. The local arithmetic portion bounds the length of the Selmer group of a specified twist under stated hypotheses. The determinant portion gives a lower certificate for the actual short wedge, including a refinement using its Plücker equations. Neither test guarantees a successful result at the source's required scales. Section 8 specifies the uniform prime estimate still needed to close the proof.

The combined original-project run compiled **43 supplemental modules and audited 49 new declarations**. The companion root replay also compiled the original conditional GRH adapter and three signed-cut derivations. The per-declaration transcripts identify the Lean host axioms.

## Replays

From the extracted archive directory, run the fast checks with Python 3.10 or later. They use the standard library alone.

```sh
python3 verify.py
```

To compile all five standalone Lean groups from fresh directories, add the option below. Use Lean 4.32.0 on PATH or set the environment variable `LEAN` to the absolute path to that compiler.

```sh
python3 verify.py --lean
```

For original-project verification, use a Git checkout containing the pinned commit. The source audit can also operate directly on the Git objects of a checkout at a different working revision. The Lake integration requires a working tree of the pinned revision and its nine locked external packages.

```sh
python3 provenance/verify_sources.py /path/to/ProveIt
python3 integration/replay.py /path/to/ProveIt
python3 integration/packet_replay.py /path/to/ProveIt
```

Run the rational extractor against the bundled original reference code with the following command. Code zero is a rejection test. The polynomial fixtures in `finite/disk_descent.py` exercise successful extractions.

```sh
python3 finite/disk_descent.py --reference-dir witness/upstream --code 0 --eps 1/4
```

The top-level `SHA256SUMS` lists the digest of every other file in the archive. From its extracted root, `sha256sum -c SHA256SUMS` verifies those bytes.

Each Lean directory records its actual build transcript. The checked object theorems have types in the repository's first-order proof calculus. Their Lean host axiom audits are in those transcripts. The statement that the closed arithmetic formula implies the analytic assertion, and the analytic and arithmetic premises of the uniform coverage and prime estimates, have separate proof obligations. A scan of the analytic project's 805 local module dependencies is included for provenance. The full Lean 4.35.0 analytic project was not rebuilt for this report.

## Typesetting

Run `latexmk -pdf report.tex` with a standard TeX Live installation, or run `pdflatex report.tex` three times. The original PDF was typeset with pdfLaTeX. Source links are pinned to a single commit. The upstream MIT license accompanies the bundled source in `native/kernel/UPSTREAM-LICENSE.txt`.
