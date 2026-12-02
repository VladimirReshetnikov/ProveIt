#!/usr/bin/env python3
"""Draw the exact doubled critical network H_2. No generated imagery."""

from pathlib import Path
import json
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D


def network(r=2):
    b = 4*r+1
    vertices = [(level, j) for level in range(1, 2*r+2) for j in range(b)]
    edges = []
    for level in range(1, 2*r+2):
        if level != r+1:
            edges += [((level,j), (level,(j+1)%b), "first" if level < r+1 else "second")
                      for j in range(b)]
    for level in range(1, 2*r+1):
        edges += [((level,j), (level+1,j), "first" if level < r+1 else "second")
                  for j in range(b)]
    return vertices, edges


def main():
    out = Path(__file__).resolve().parent.parent / "figures"
    r, b = 2, 9
    vertices, edges = network(r)
    degree = dict.fromkeys(vertices, 0)
    edge_set = set()
    for u,v,_ in edges:
        degree[u] += 1
        degree[v] += 1
        key = tuple(sorted((u,v)))
        assert key not in edge_set
        edge_set.add(key)
    assert len(vertices) == 45 and len(edges) == 72 and max(degree.values()) == 4
    assert all(degree[(r+1,j)] == 2 for j in range(b))
    assert all(u[0] != r+1 or v[0] != r+1 for u,v,_ in edges)

    # Vertex j=0 lies at the top. All straight edges give a planar drawing:
    # the polygon at radius k stays outside radius k-1 for k<=5 and b=9.
    assert all(k*math.cos(math.pi/b) > k-1 for k in range(2,6))
    pos = {(level,j):(level*math.cos(math.pi/2-2*math.pi*j/b),
                      level*math.sin(math.pi/2-2*math.pi*j/b))
           for level,j in vertices}
    colors = {"first":"#285B85", "second":"#168579", "boundary":"#DBA53B"}
    plt.rcParams.update({
        "font.family":"DejaVu Sans", "font.size":9,
        "pdf.fonttype":42, "ps.fonttype":42,
        "axes.linewidth":0.6, "savefig.facecolor":"white"
    })
    fig = plt.figure(figsize=(5,5.7), facecolor="white")
    ax = fig.add_axes([0.04,0.14,0.92,0.78])
    for u,v,copy in edges:
        x1,y1 = pos[u]; x2,y2 = pos[v]
        ax.plot([x1,x2],[y1,y2],color=colors[copy],lw=1.25,
                solid_capstyle="round", zorder=1)
    for name, levels in [("first",range(1,r+1)), ("second",range(r+2,2*r+2)),
                        ("boundary",[r+1])]:
        sites = [pos[(level,j)] for level in levels for j in range(b)]
        ax.scatter([x for x,y in sites],[y for x,y in sites],
                   s=32 if name=="boundary" else 24,
                   c=colors[name],edgecolors="white",linewidths=.7,zorder=3)
    ax.set(aspect="equal",xlim=(-5.4,5.4),ylim=(-5.4,5.4))
    ax.axis("off")
    fig.text(.5,.973,r"The doubled planar network $H_2$",ha="center",va="top",
             fontsize=13,color="#16344C",fontweight="semibold")
    fig.text(.5,.933,r"45 vertices  $\cdot$  72 edges  $\cdot$  maximum degree 4",
             ha="center",va="top",fontsize=9,color="#4B5563")
    handles = [Line2D([],[],marker="o",linestyle="",markersize=5.5,
                      markerfacecolor=colors[name],markeredgecolor="none",label=label)
               for name,label in [("first","First disk"),("boundary","Shared boundary"),
                                  ("second","Second disk")]]
    fig.legend(handles=handles,loc="lower center",bbox_to_anchor=(.5,.071),
               ncol=3,frameon=False,columnspacing=1.4,handletextpad=.35,
               fontsize=8.5)
    fig.text(.5,.043,"The gold vertices are shared; no cycle joins them.",
             ha="center",va="center",fontsize=8.5,color="#4B5563")
    fig.savefig(out/"doubled_planar_network.pdf",bbox_inches=None)
    fig.savefig(out/"doubled_planar_network.png",dpi=240,bbox_inches=None)
    plt.close(fig)
    data={"r":r,"boundary_vertices":b,"vertices":len(vertices),"edges":len(edges),
          "maximum_degree":max(degree.values()),
          "degree_counts":{str(k):sum(d==k for d in degree.values()) for k in sorted(set(degree.values()))},
          "vertices_by_level":2*r+1,"shared_boundary_level":r+1,
          "cycles_on_shared_boundary":False,
          "straight_line_planarity_certificate":"k*cos(pi/9)>k-1 for k=2,...,5"}
    (out/"doubled_planar_network.json").write_text(json.dumps(data,indent=2)+"\n")
    print(json.dumps(data,indent=2))


if __name__ == "__main__":
    main()
