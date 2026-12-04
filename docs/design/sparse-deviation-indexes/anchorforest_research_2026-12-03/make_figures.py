#!/usr/bin/env python3
"""Generate exact schematic and measured operation-count figures."""
from pathlib import Path
import csv
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch
from matplotlib.lines import Line2D

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
INK, TEAL, RED, AMBER, GREY = "#183349", "#007f78", "#bf4d4b", "#bd811d", "#9aaab7"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9,
                     "pdf.fonttype": 42, "ps.fonttype": 42})

def draw_edge(ax, pos, u, v, color=GREY, style="-", width=1.6, curve=0.0):
    if curve:
        p = FancyArrowPatch(pos[u], pos[v], arrowstyle="-",
                            connectionstyle=f"arc3,rad={curve}",
                            color=color, linewidth=width, linestyle=style,
                            shrinkA=6, shrinkB=6, zorder=1)
        ax.add_patch(p)
    else:
        ax.plot([pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]],
                color=color, linestyle=style, linewidth=width, zorder=1)

def compression():
    pos = {0:(0,3.8),1:(0,3.0),2:(-1.25,2.15),3:(-2.1,1.2),
           4:(-2.1,.2),5:(-.65,1.2),6:(-1.1,.2),7:(-1.1,-.7),
           8:(.15,.2),9:(.15,-.7),10:(1.35,2.15),11:(1.0,1.2),
           12:(1.0,.2),13:(2.0,1.2),14:(2.0,.2)}
    edges = [(0,1),(1,2),(2,3),(3,4),(2,5),(5,6),(6,7),
             (5,8),(8,9),(1,10),(10,11),(11,12),(10,13),(13,14)]
    kept = {0,1,2,3,4,9,10,11}
    geometric = [(0,1),(1,2),(2,3),(3,4),(2,9),(1,10),(10,11)]
    fig, axes = plt.subplots(1,2,figsize=(9.6,4.6))
    for index, ax in enumerate(axes):
        show = edges if index == 0 else geometric
        for u,v in show:
            color, style, width = GREY, "-", 1.6
            if (u,v)==(2,3): color,style,width=RED,"--",2.1
            if (u,v)==(10,11): color,width=AMBER,3
            draw_edge(ax,pos,u,v,color,style,width)
        draw_edge(ax,pos,4,9,TEAL,width=2.3,curve=.60)
        vertices = pos if index == 0 else kept
        for v in vertices:
            active = v in kept
            ax.scatter(*pos[v],s=190 if active else 130,
                       facecolor="white" if active else "#eff2f4",
                       edgecolor=INK if active else GREY,linewidth=1.1,zorder=3)
            ax.text(*pos[v],str(v),ha="center",va="center",fontsize=8,
                    color=INK if active else "#677987",zorder=4)
        ax.set_title("Original vertex universe: 15 vertices" if index == 0
                     else "Maintained geometry: 8 virtual vertices",
                     loc="left",fontweight="bold",color=INK,fontsize=10,pad=10)
        if index:
            ax.annotate("unchanged corridor\n2 - 5 - 8 - 9",
                        xy=(-.55,.74),xytext=(.10,.45),fontsize=8,
                        color=INK,ha="left",va="center",
                        arrowprops={"arrowstyle":"-","color":GREY})
        ax.set_xlim(-2.65,2.55);ax.set_ylim(-1.55,4.15);ax.axis("off")
    handles = [Line2D([0],[0],color=RED,linestyle="--",linewidth=2,label="Deleted base edge"),
               Line2D([0],[0],color=TEAL,linewidth=2,label="Inserted nonbase link"),
               Line2D([0],[0],color=AMBER,linewidth=3,label="Changed base label")]
    fig.legend(handles=handles,loc="lower center",ncol=3,frameon=False,
               bbox_to_anchor=(.5,.015),fontsize=9)
    fig.subplots_adjust(left=.025,right=.985,top=.91,bottom=.12,wspace=.14)
    fig.savefig(OUT/"compression.pdf")
    fig.savefig(OUT/"compression.png",dpi=180)
    plt.close(fig)

def measured_counts():
    with (HERE/"results/operation_counts.csv").open(newline="") as f:
        rows=list(csv.DictReader(f))
    x=[int(r["base_vertices"]) for r in rows]
    fig,ax=plt.subplots(figsize=(8,4.3))
    for key,label,color,mark in [
        ("avl_nodes","Persistent AVL nodes allocated",INK,"o"),
        ("backend_vertices_scanned","Compressed vertices scanned",TEAL,"s"),
        ("search_vertices","DFS vertices visited",AMBER,"^")]:
        y=[int(r[key]) for r in rows]
        ax.plot(x,y,label=f"{label}: {y[0]:,}",color=color,marker=mark,
                linewidth=2,markersize=5)
    ax.set_xscale("log",base=2)
    ax.set_yscale("log",base=2)
    ax.set_xticks(x,labels=[f"{v:,}" for v in x])
    ax.set_yticks([200,383,1410],labels=["200","383","1,410"])
    ax.set_ylim(140,2300)
    ax.set_xlabel("Number of original base vertices (log scale)")
    ax.set_ylabel("Total online count (log scale)")
    ax.grid(axis="x",alpha=.18);ax.grid(axis="y",alpha=.18)
    ax.set_title("Same sparse scenario, longer unchanged paths",loc="left",
                 color=INK,fontweight="bold",pad=15)
    ax.legend(loc="upper center",bbox_to_anchor=(.5,-.24),ncol=1,frameon=False,
              fontsize=8)
    for side in ["top","right"]:ax.spines[side].set_visible(False)
    fig.text(.10,.025,"11 edits + 55 queries; peak support k = 5.\n"
             "Reference compression counters, not top-tree timings.",
             fontsize=8,color="#536777")
    fig.subplots_adjust(left=.10,right=.98,top=.86,bottom=.40)
    fig.savefig(OUT/"subdivision_counts.pdf")
    fig.savefig(OUT/"subdivision_counts.png",dpi=180)
    plt.close(fig)

if __name__=="__main__":
    compression()
    measured_counts()
    print("Created compression and subdivision-count figures.")
