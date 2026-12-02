# Final PDF build and layout check

The combined manuscript was built successfully with the included
offline build script, using three passes of pdfLaTeX with shell escape
disabled. The final result is a **27-page PDF**.

The final compiler log contains no undefined references or citations,
no multiply defined labels, no overfull or underfull boxes, and no
request for another cross-reference pass. Its sole package warning
reports that shell escape is disabled; all figures are supplied as
PDFs, so no external figure conversion is required.

All 27 pages were rendered with Poppler at 90 dpi and visually reviewed
in page contact sheets. The main theorem page, the prime-power theorem,
and the experimental figure page were also inspected individually.
The review found no clipped formulas, overlapping text, missing
characters, broken figure labels, or content outside the page.

The PDF has 19 outline entries and 112 internal/external links.
Text extraction found no unresolved question-mark placeholders. Title
and author metadata are present, and the document is not encrypted.

The ten inspected source files for which pinned Git-tree blob
identifiers were recorded match those identifiers byte for byte.
The retrieval cache had appended one trailing newline; that newline
was removed only when the result exactly matched the pinned blob.
The source manifest records the resulting content hashes.

These are build, provenance, and presentation checks. They are separate
from the mathematical reviews and do not constitute formal verification.
