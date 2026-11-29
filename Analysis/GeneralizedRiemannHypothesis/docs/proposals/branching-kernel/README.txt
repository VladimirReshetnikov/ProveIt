A smaller kernel for the integral branching step

Read branching.pdf, or compile branching.tex with pdflatex. The PDF is a typeset rendering of the same manuscript. Source line references and immutable links are in sources.tsv. proposal-comparison.tsv records the 16 current packages at commit 250b88588f2c0baa9d32559c474f2b5b1b8dec33. The paper also discusses the embedded historical comparisons and the upstream compact edition.

Run the exact example checks with Node.js:
  node verify-branching.js

The expected output is recorded in check-results.json. The verifier constructs the specialized kernel in independent variables representing the residual frame. It uses the factorial-weighted monomial pairing and determinants over the integers. It does not assume that the pivot is invertible. Finite examples supplement the general proof in the paper.

Run the source audit on a ProveIt checkout at the pinned revision:
  python3 audit-source.py /path/to/ProveIt

The proposed Lean changes have not been elaborated. The physical-line footprint is gross. A build against the pinned toolchain is required to determine net code savings and kernel verification status.
