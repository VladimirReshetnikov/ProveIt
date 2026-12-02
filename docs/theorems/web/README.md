# Web theorem catalog

This directory catalogs the main results published in three public
repositories: [`anthropics/formal-math`](anthropic/README.md),
[`openai/math`](openai/README.md) and
[`AxiomMath/erh-totally-real`](axiommath/README.md). Each entry has the full
statement and, where the repository provides them, the Lean declarations and
proof links. Each source repository is pinned to the commit its vendor page
names.

The catalog was written as a single 16.8 MB file, `theorems.md`. That file has
been split into the directory tree described below; its text is unchanged.

## Layout

Results are grouped by vendor, then by category, then by result family or
project:

```text
web/
├── README.md                     this file
├── ATTRIBUTION.md                source attribution and license
├── anthropic/
│   ├── README.md                 repository snapshot, notes, categories
│   ├── number-theory/
│   │   ├── README.md             projects in the category
│   │   └── zeta-zeros/           one project
│   │       ├── README.md         paper, sources, links to the files below
│   │       ├── statements.md     natural-language statements
│   │       └── lean.md           Lean declarations and proofs
│   └── theoretical-computer-science/
│       ├── fine-grained-algorithms/, k-cnf-counting-and-eth/,
│       │   arithmetic-circuit-lower-bounds/      (same three files)
│       └── lattice-cryptography/
│           ├── README.md         project overview and shared notation
│           ├── lean-notation.md  Lean definitions used by the statements
│           └── paper-1-…/ … paper-4-…/           (same three files)
├── openai/
│   ├── README.md                 snapshot, coverage, numbered family index
│   └── <category>/               17 categories from the repository's overview
│       ├── README.md             families in the category
│       └── <NNN>-<title>/        one result family
│           ├── README.md         synopsis and list of manuscripts
│           ├── <NNN.k>-<title>.md   one manuscript's statements
│           └── lean.md           Lean proofs and formalization scope
└── axiommath/
    ├── README.md
    └── number-theory/
        └── erh-totally-real/     README.md, statements.md, lean.md
```

| Vendor | Categories | Projects or families | Statement files | Lean files |
| --- | ---: | ---: | ---: | ---: |
| [Anthropic](anthropic/README.md) | 2 | 5 | 8 | 9 |
| [OpenAI](openai/README.md) | 17 | 375 | 730 | 375 |
| [AxiomMath](axiommath/README.md) | 1 | 1 | 1 | 1 |

### Categories

The OpenAI categories are the seventeen sections of the repository's own
[`overview.tex`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/overview.tex),
which assigns every numbered family to one section. The Anthropic and
AxiomMath projects use the same category names: the zeta-zero project and the
AxiomMath ERH results are under number theory, and the algorithm, complexity
and lattice projects are under theoretical computer science. The four lattice
papers form a further level below their project.

### Statements and Lean

Each project or family keeps natural-language statements and Lean material in
separate files.

- **OpenAI.** A manuscript's statements are in its own file. The family's
  "Lean proofs and exact formalization scope" section is in `lean.md`.
- **Anthropic and AxiomMath.** The catalog interleaved Lean with the
  statements, so it was separated by rule. `lean.md` receives:
  - `lean` code blocks, such as the complete formal statements;
  - lines or line endings that begin with a Lean label, such as
    **Lean proof:**, **Proof:**, **Proofs:**, **Statement URL:**,
    **Lean coverage:**, **Lean declaration:** or **Source and Lean proof:**;
  - table columns headed "Lean declaration". The statement table keeps the
    other columns, and the Lean table repeats the ID column.

  Under each heading, `lean.md` repeats the statement file's heading, so an
  entry can be found in both files under the same title. Prose that only
  mentions a Lean file or name, such as a coverage note, stays with the
  statements as context.

### What changed in the split

The catalog's text was moved, not edited. A script checked that every line of
`theorems.md` appears exactly once in the tree. Only these changes were made:

- heading levels were adjusted to each new file;
- titles, breadcrumb lines and lists of files were added;
- links to anchors inside the catalog were rewritten to point into the new
  files;
- the catalog's table of contents was replaced by this file and the
  vendor and category READMEs;
- the source attribution and license section is now
  [`ATTRIBUTION.md`](ATTRIBUTION.md).

Formulas were not changed.

## Hexagon catalogs

Two standalone PDF catalogs, with their LaTeX sources, survey results
deposited on [Hexagon](https://hexagonmath.org). Hexagon is a deposit
platform that states it does not peer-review its papers. These catalogs are
separate from the vendor tree above:

- [`hexagon_catalog.pdf`](hexagon_catalog.pdf), from
  [`hexagon_catalog.tex`](hexagon_catalog.tex), is titled *Important
  Mathematics and Computer Science on Hexagon* (43 pages). It has 50
  principal profiles on three reading paths:
  - number theory, algebra and arithmetic geometry;
  - computer science and quantum information;
  - analysis, geometry and probability.

  It adds 21 further results and 4 context entries.
- [`hexagon_complexity_catalog.pdf`](hexagon_complexity_catalog.pdf), from
  [`hexagon_complexity_catalog.tex`](hexagon_complexity_catalog.tex), is
  titled *A Catalog of Important Asymptotic Complexity Results on Hexagon*
  (24 pages). It has 30 detailed entries across 5 subject areas.

Both are dated 2 December 2026. They assess the significance and scope of
the reported results and record each deposit's own verification evidence.
They do not certify the proofs.

## Main theorem catalog: Anthropic, OpenAI, and AxiomMath

**Snapshot date: 1 December 2026.**

This catalog collects the main mathematical results stated in the three repositories requested, with full theorem statements, source URLs, and Lean proof URLs wherever the repositories provide them. It preserves hypotheses, parameter ranges, quantifier order, and distinctions between printed statements and the available formalization.

<a id="coverage"></a>

## Coverage and reading guide

| Repository | Material covered | Main-result entries in this catalog |
|---|---|---|
| [anthropics/formal-math](https://github.com/anthropics/formal-math) | All five project directories, including all four lattice papers | 56 numbered results or closely related result groups in A1–A4; all 132 repository-designated main lattice statements in A5 |
| [openai/math](https://github.com/openai/math) | All 375 numbered families and all 730 linked manuscripts in `CONTENTS.md` | 2,899 selected result environments, together with the setup and referenced conditions needed to read them |
| [AxiomMath/erh-totally-real](https://github.com/AxiomMath/erh-totally-real) | All seven entries in the README's main-results table | Seven full mathematical statements and their named Lean declarations |

### What is counted as a main theorem

The source repositories organize results differently, so the catalog follows their own public result surfaces. For Anthropic it uses the designated main-result declarations and the numbered theorem/corollary statements of the associated algorithm paper; the separately advertised zeta certificate results are included as well. The lattice project explicitly distinguishes 132 main statements from its intermediate results, and all 132 are included. For OpenAI it covers theorem, corollary, proposition, and advertised lemma statements in introductions and main-results sections, adds explicitly designated main statements and later results directly advertised or referenced there, and includes broader theorem statements where a manuscript lacks a separate main-results block. For AxiomMath it follows the seven-item public table.

This is a catalog of main results rather than every internal lemma, imported Mathlib theorem, or implementation invariant. Introductory and detailed restatements are sometimes retained, or grouped explicitly, to preserve the source correspondence; the counts are therefore counts of catalog entries or statement environments, not counts of logically independent discoveries.

### Full statements and notation

Statements appear in mathematical prose with LaTeX formulas. Shared hypotheses immediately preceding a table apply to every row. The technically extensive lattice statements are also supplied as **complete, exact Lean proposition bodies**, with source descriptions, links to the actual proof declarations, and an expandable notation reference. A `def … : Prop` in that project defines the proposition; the separately linked theorem proves it.

For the OpenAI manuscripts, original source labels such as `thm:main` identify statements when the printed theorem number is generated by LaTeX. Each statement has a source link, and each manuscript has a PDF link for its printed numbering. Source-specific definitions, hypotheses, and conventions are retained or linked. Main results can legitimately depend on those definitions; the catalog does not silently strengthen them by dropping assumptions.

### Lean coverage labels

A linked Lean development is not automatically a formalization of every result in its paper. The catalog records the repository's exact scope notes and distinguishes full statements, restricted cases, supporting results, conditional implications, and cases where no Lean proof is listed. Anthropic's intentionally incomplete `Challenge/` files are labeled as statements, not as completed proofs. AxiomMath's seven public results explicitly depend on three external literature axioms, described in its section.

The statements and proof-status descriptions here are a source inventory, not an independent verification of mathematical correctness or a fresh Lean build.

### Reproducible source snapshots

| Repository | Default branch inspected | Commit used for source and proof permalinks |
|---|---|---|
| Anthropic | `main` | [`487d55985d80f85f6b749248c513ec43eae38336`](https://github.com/anthropics/formal-math/commit/487d55985d80f85f6b749248c513ec43eae38336) |
| OpenAI | `main` | [`3344da59991ed94f9ba711217b29c1d760badfa6`](https://github.com/openai/math/commit/3344da59991ed94f9ba711217b29c1d760badfa6) |
| AxiomMath | `main` | [`c578e9b1b80b7d649bde82eb8f0ff02d176ae301`](https://github.com/AxiomMath/erh-totally-real/commit/c578e9b1b80b7d649bde82eb8f0ff02d176ae301) |

---

Source attribution and license: [`ATTRIBUTION.md`](ATTRIBUTION.md).
