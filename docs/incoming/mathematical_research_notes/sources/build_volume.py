"""Compile the four standalone papers and assemble the bookmarked reader PDF.

Run 'python build_volume.py' in any directory. Requires pdfLaTeX (TeX Live)
and PyMuPDF. Python scripts that check the mathematics use the standard
library only.
"""
from pathlib import Path
import shutil
import subprocess
import tempfile
import fitz

SOURCE = Path(__file__).resolve().parent
PAPERS = [
    ("ramsey/multiplicity", "I. The exponent of many-color Ramsey multiplicity"),
    ("diophantine/integral_orbits", "II. Infinitely many integral points on smooth quartics"),
    ("lucas/lucas", "III. Which splitting laws are independent of Lucas ranks?"),
    ("gaussian/stationary-cumulants", "IV. A degree-three threshold for stationary Gaussian squares"),
]


def compile_tex(stem, temp):
    tex = SOURCE / (stem + ".tex")
    outdir = temp / tex.stem
    outdir.mkdir()
    command = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
               f"-output-directory={outdir}", tex.name]
    for _ in range(2):
        subprocess.run(command, cwd=tex.parent, check=True)
    return outdir / (tex.stem + ".pdf")


def assemble(overview, papers, target):
    result = fitz.open()
    toc = [[1, "Overview", 1]]
    headings = []
    with fitz.open(overview) as front:
        result.insert_pdf(front)
    for (stem, title), pdf in zip(PAPERS, papers):
        start = len(result)
        headings.append(start)
        with fitz.open(pdf) as chapter:
            result.insert_pdf(chapter)
            # insert_pdf omits named destinations. Resolve each LaTeX
            # cross-reference before closing the original chapter.
            for page in chapter:
                for link in page.get_links():
                    if link["kind"] == fitz.LINK_NAMED and link.get("page", -1) >= 0:
                        destination = chapter[link["page"]]
                        point = link["to"] * destination.transformation_matrix
                        result[start + page.number].insert_link({
                            "kind": fitz.LINK_GOTO, "from": link["from"],
                            "page": start + destination.number, "to": point,
                        })
            toc.append([1, title, start + 1])
            for level, name, page in chapter.get_toc():
                if page > 0:
                    toc.append([level + 1, name, start + page])
    # The table of contents on the first page also opens each chapter directly.
    frontpage = result[0]
    for tag, target_page in zip(("EXTREMAL COMBINATORICS", "DIOPHANTINE GEOMETRY",
                                  "ARITHMETIC STATISTICS", "ALGEBRAIC COMPLEXITY"), headings):
        hits = frontpage.search_for(tag)
        if hits:
            y = hits[0].y0
            frontpage.insert_link({"kind": fitz.LINK_GOTO, "from": fitz.Rect(68, y-2, 542, y+35),
                                   "page": target_page, "to": fitz.Point(0, 0)})
    result.set_toc(toc)
    result.set_metadata({"title": "Four theorems from recent mathematical proof repositories",
                         "subject": "Ramsey multiplicity, integral points, Lucas ranks, and Gaussian cumulants"})
    result.save(target, garbage=4, deflate=True)
    result.close()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        overview = compile_tex("overview", tmp)
        chapter_pdfs = [compile_tex(stem, tmp) for stem, _ in PAPERS]
        for (stem, _), pdf in zip(PAPERS, chapter_pdfs):
            shutil.copyfile(pdf, SOURCE / (stem + ".pdf"))
        assemble(overview, chapter_pdfs, SOURCE.parent / "research_notes.pdf")
