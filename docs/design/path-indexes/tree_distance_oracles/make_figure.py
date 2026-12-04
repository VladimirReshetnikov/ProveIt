"""Regenerate distance_figure.tex with the reference index and Python's standard library."""
from pathlib import Path
from tree_index import TreeProductIndex


def panel(entries, high, color):
    n = len(entries)
    cell = 6
    size = n * cell
    lines = [r"\begin{picture}(" + f"{size},{size})"]
    for row, values in enumerate(entries):
        for column, value in enumerate(values):
            fraction = abs(value) / high
            rgb = ",".join(str(round(249 + fraction * (channel - 249))) for channel in color)
            lines.append(r"\put(" + f"{column*cell},{(n-1-row)*cell}" +
                         r"){\color[RGB]{" + rgb + r"}\rule{6.07pt}{6.07pt}}")
    lines.append(r"\end{picture}")
    return "\n".join(lines)


def main():
    edges = [((v - 1) // 2, v, 1 + int(v % 3 == 0)) for v in range(1, 31)]
    leaves = [(v,) for v in range(15, 31)]
    idx = TreeProductIndex([edges], leaves, leaves, leaf_limit=8)
    getter = (idx.query, idx.coarse, idx.correction)
    matrices = [[[f(i, j) for j in range(16)] for i in range(16)] for f in getter]
    assert all(matrices[0][i][j] == matrices[1][i][j] + matrices[2][i][j]
               for i in range(16) for j in range(16))
    max_distance = max(max(row) for m in matrices[:2] for row in m)
    max_error = max(abs(z) for row in matrices[2] for z in row)
    labels = (r"Distance $M$", r"Product $XY$", r"Correction $S$")
    panels = [panel(m, max_distance if k < 2 else max_error,
                    (30, 88, 107) if k < 2 else (164, 66, 42))
              for k, m in enumerate(matrices)]
    output = (r"\begingroup\setlength{\unitlength}{1pt}" + "\n" +
              r"\begin{tabular}{@{}c@{\hspace{12pt}}c@{\hspace{12pt}}c@{}}" + "\n" +
              " & ".join(panels) + r" \\[3pt]" + "\n" + " & ".join(labels) +
              "\n" + r"\end{tabular}\endgroup" + "\n")
    Path(__file__).with_name("distance_figure.tex").write_text(output)
    print(f"width={idx.width}, corrections={idx.stats['nonzero_corrections']}, "
          f"distance and product scale 0..{max_distance}, correction scale 0..-{max_error}")


if __name__ == "__main__":
    main()
