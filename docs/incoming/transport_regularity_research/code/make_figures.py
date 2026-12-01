#!/usr/bin/env python3
"""Regenerate the paper's vector figures (PDF and SVG) and PNG previews."""
from pathlib import Path
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

OUT=Path(__file__).resolve().parents[1]/"figures"
OUT.mkdir(parents=True,exist_ok=True)
plt.rcParams.update({
    "font.family":"DejaVu Serif",
    "mathtext.fontset":"dejavuserif",
    "font.size":10,
    "axes.titlesize":11,
    "axes.labelsize":10,
    "legend.fontsize":8.5,
    "pdf.fonttype":42,
    "ps.fonttype":42,
    "axes.spines.top":False,
    "axes.spines.right":False,
    "savefig.facecolor":"white",
})
BLUE="#245A81"
TEAL="#16766B"
ORANGE="#C56636"
GRAY="#5B626B"
LIGHT="#E7ECF0"

def save(fig,name):
    for ext in ["pdf","svg"]:
        fig.savefig(OUT/f"{name}.{ext}",bbox_inches="tight")
    fig.savefig(OUT/f"{name}.png",dpi=220,bbox_inches="tight")
    plt.close(fig)

def cap_figure():
    a=1/16
    y=np.linspace(-1,1,501)
    c=1-2*a
    zero=np.full_like(y,c)
    tilted=c-a*y
    midpoint=c-(a/2)*y
    fig,axes=plt.subplots(1,2,figsize=(7.8,3.55),
                          gridspec_kw={"width_ratios":[1,1.15]})
    for ax in axes:
        ax.add_patch(Rectangle((-1,-1),2,2,facecolor="white",
                               edgecolor=GRAY,lw=.9,zorder=0))
        ax.fill_betweenx(y,np.maximum(zero,tilted),1,color=LIGHT,zorder=1)
        ax.fill_betweenx(y,np.minimum(zero,tilted),np.maximum(zero,tilted),
                         where=y>=0,color=BLUE,alpha=.27,zorder=2)
        ax.fill_betweenx(y,np.minimum(zero,tilted),np.maximum(zero,tilted),
                         where=y<=0,color=ORANGE,alpha=.31,zorder=2)
        ax.plot(zero,y,color=GRAY,lw=1.3,label=r"$H_0$ boundary",zorder=3)
        ax.plot(tilted,y,color=BLUE,lw=1.6,label=r"$H_a$ boundary",zorder=3)
        ax.plot(midpoint,y,color=TEAL,lw=1.3,ls=(0,(4,2)),
                label=r"Fixed sampler: $H_{a/2}$",zorder=3)
        ax.set_ylim(-1.04,1.04)
        ax.set_xlabel(r"Source coordinate $x_1$")
        ax.set_ylabel(r"$x_2$")
        ax.grid(False)
    axes[0].set_xlim(-1.04,1.04)
    axes[0].set_aspect("equal")
    axes[0].set_xticks([-1,0,1])
    axes[0].set_yticks([-1,0,1])
    axes[0].set_title("Uniform source square")
    axes[0].text(-.47,.03,r"Mass $1-a$",ha="center",va="center",color=GRAY)
    axes[0].text(.91,0,r"$a$",ha="center",va="center",color=GRAY,fontsize=9)
    axes[1].set_xlim(c-1.22*a,1.012)
    axes[1].set_xticks([c-a,c,1])
    axes[1].set_xticklabels([r"$1-3a$",r"$1-2a$","1"])
    axes[1].set_yticks([-1,0,1])
    axes[1].set_title(r"Boundary region, horizontally enlarged")
    axes[1].text(c-.7*a,.70,r"$H_a\setminus H_0$",color=BLUE,
                 ha="left",va="center",fontsize=9)
    axes[1].text(c+.31*a,-.75,r"$H_0\setminus H_a$",color=ORANGE,
                 ha="left",va="center",fontsize=9)
    fig.legend(*axes[1].get_legend_handles_labels(),loc="lower center",
               bbox_to_anchor=(.5,-.04),ncol=3,frameon=False)
    fig.subplots_adjust(wspace=.30,bottom=.19,top=.87)
    fig.suptitle(r"Tilting a rare cell changes its occupants but preserves its mass",
                 y=1.01,fontsize=12)
    save(fig,"source_caps")

def frontier_figure():
    tau=np.linspace(0,1,501)
    budget=tau*tau*(3-2*tau)
    mismatch=(1-tau)**2
    fig,ax=plt.subplots(figsize=(6.7,3.9))
    ax.fill_between(budget,mismatch,1,color=LIGHT,alpha=.65)
    ax.plot(budget,mismatch,color=BLUE,lw=2.2)
    ax.scatter([0,.5,1],[1,.25,0],s=31,color=[BLUE,TEAL,ORANGE],zorder=5)
    ax.annotate(r"Exact optimal maps: $\tau=0$",xy=(0,1),xytext=(.12,.91),
                arrowprops={"arrowstyle":"-","color":GRAY,"lw":.7},
                fontsize=9,color=GRAY)
    ax.annotate(r"$\tau=\frac{1}{2}$: half the critical budget",
                xy=(.5,.25),xytext=(.48,.55),
                arrowprops={"arrowstyle":"-","color":TEAL,"lw":.8},
                fontsize=9,color=TEAL)
    ax.annotate(r"Common labels: $\tau=1$",xy=(1,0),xytext=(.60,.12),
                arrowprops={"arrowstyle":"-","color":ORANGE,"lw":.8},
                fontsize=9,color=ORANGE)
    ax.set_xlabel(r"Normalized excess-cost budget $24\varepsilon/a^2$")
    ax.set_ylabel(r"Minimum normalized mismatch $4\rho(A\triangle B)/a$")
    ax.set_xlim(-.025,1.025)
    ax.set_ylim(-.035,1.055)
    ax.set_xticks([0,.25,.5,.75,1])
    ax.set_yticks([0,.25,.5,.75,1])
    ax.grid(alpha=.18,lw=.6)
    ax.set_title("Exact tradeoff for approximate endpoint samplers",pad=12)
    ax.text(.61,.81,r"$24\varepsilon/a^2=\tau^2(3-2\tau)$"+"\n"+
            r"$4\rho(A\triangle B)/a=(1-\tau)^2$",
            ha="center",va="center",fontsize=10,
            bbox={"facecolor":"white","edgecolor":"none","alpha":.85,"pad":7})
    save(fig,"budget_frontier")

def logsumexp2(xs):
    m=max(xs)
    return m+math.log2(sum(2.0**float(x-m) for x in xs))

def variation_figure():
    js=np.arange(1,25)
    fig,ax=plt.subplots(figsize=(6.9,4.0))
    for p,color in [(2,BLUE),(2.5,TEAL),(2.8,ORANGE),(3,GRAY)]:
        logterms=[(3-p)*j*j-2*j+1-3*p for j in js]
        vals=[logsumexp2(logterms[:k]) for k in range(1,len(js)+1)]
        ax.plot(js,vals,lw=2.0,color=color,
                ls="--" if p==3 else "-",label=rf"$p={p:g}$")
    ax.set_xlim(1,24)
    ax.set_ylim(-18,545)
    ax.set_xticks([1,5,10,15,20,24])
    ax.set_xlabel(r"Number of included stages $J$")
    ax.set_ylabel(r"$\log_2$ of marked-pulse variation lower bound")
    ax.grid(alpha=.19,lw=.6)
    ax.legend(loc="upper left",frameon=False,ncol=2)
    ax.set_title("One path; every exponent below three fails",pad=12)
    ax.text(.035,.70,
            r"$\sum_{j=1}^{J}2^{(3-p)j^2-2j+1-3p}$",
            transform=ax.transAxes,fontsize=12,color=GRAY,
            bbox={"facecolor":"white","edgecolor":"none","alpha":.9,"pad":5})
    ax.text(.45,.91,r"$p=3$: the displayed contribution is summable",
            transform=ax.transAxes,ha="left",fontsize=8.5,color=GRAY)
    save(fig,"variation_growth")

if __name__=="__main__":
    cap_figure()
    frontier_figure()
    variation_figure()
    print("Created source_caps, budget_frontier, variation_growth (PDF/SVG/PNG).")

