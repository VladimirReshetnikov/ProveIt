"""Draw the exact reflection example used in the paper (requires matplotlib)."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

root = Path(__file__).resolve().parents[1]
out = root / "figures"
out.mkdir(exist_ok=True)
fig, axes = plt.subplots(1, 2, figsize=(7.2, 3.0))
edges = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)]
for ax, sign, title in zip(axes, (1, -1), ("First realization", "Second realization")):
    pts = [(0, 0), (4, 0), (1, 2), (3, sign * 3)]
    for a, b in edges:
        ax.plot([pts[a][0], pts[b][0]], [pts[a][1], pts[b][1]],
                color="#146976", lw=1.8, zorder=1)
    for label, (x, y) in zip("ABCD", pts):
        ax.scatter([x], [y], s=28, color="#162c42", zorder=2)
        offset = (-13, -13) if label == "A" else (7, 3)
        if label == "D" and sign < 0:
            offset = (7, -10)
        ax.annotate(label, (x, y), xytext=offset, textcoords="offset points",
                    fontsize=11, color="#162c42")
    ax.set_aspect("equal")
    ax.set_xlim(-.6, 4.8)
    ax.set_ylim(-3.6, 3.7)
    ax.axis("off")
    ax.set_title(title, fontsize=11, color="#162c42")
fig.subplots_adjust(wspace=.25, top=.88, bottom=.02, left=.02, right=.98)
fig.savefig(out / "reflection_example.pdf", bbox_inches="tight")
fig.savefig(out / "reflection_example.png", dpi=180, bbox_inches="tight")
plt.close(fig)
print("Wrote figures/reflection_example.pdf and .png")

