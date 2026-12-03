#!/usr/bin/env python3
"""Render the optimal shape density and clearly labeled numerical diagnostics."""
from __future__ import annotations
import argparse
import json
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import matplotlib.tri as mtri
from verify_tensor import AREA, CONSTANT, DIMENSION_AREA, area_density


def save(fig,stem):
    fig.savefig(stem.with_suffix('.pdf'),bbox_inches='tight')
    fig.savefig(stem.with_suffix('.png'),dpi=180,bbox_inches='tight')
    plt.close(fig)


def density_figure(output):
    mesh=180
    w=np.array([[i/mesh,j/mesh,(mesh-i-j)/mesh]
                for i in range(1,mesh-1) for j in range(1,mesh-i)])
    x=w[:,1]+w[:,2]/2
    y=np.sqrt(3)*w[:,2]/2
    tri=mtri.Triangulation(x,y)
    values=area_density(w)/AREA
    fig,ax=plt.subplots(figsize=(7.0,5.2))
    plot=ax.tripcolor(tri,values,shading='gouraud',cmap='viridis',vmin=0,vmax=2.7)
    ax.plot([0,1,.5,0],[0,0,np.sqrt(3)/2,0],color='#19324c',linewidth=1.3)
    ax.text(-.025,-.035,r'$w_1=1$',ha='right',va='top',fontsize=11)
    ax.text(1.025,-.035,r'$w_2=1$',ha='left',va='top',fontsize=11)
    ax.text(.5,np.sqrt(3)/2+.035,r'$w_3=1$',ha='center',va='bottom',fontsize=11)
    ax.scatter([.5],[np.sqrt(3)/6],s=18,facecolor='white',edgecolor='#19324c',linewidth=.7)
    ax.set_title('Asymptotically optimal distribution of matrix shapes',fontsize=13,pad=22)
    ax.set_aspect('equal');ax.axis('off')
    bar=fig.colorbar(plot,ax=ax,fraction=.042,pad=.10)
    bar.set_label(r'Probability density $\rho(w)/V$ in coordinates $(w_1,w_2)$',fontsize=9)
    fig.text(.50,.03,r'$V=\pi(3\log 2-2)$;   $\rho(w)=\sqrt{w_1w_2w_3}/\prod_j(1-w_j)$',
             ha='center',fontsize=11)
    fig.subplots_adjust(bottom=.13)
    save(fig,output/'optimal_shape_density')


def cutoff_figure(data,output):
    area=json.loads((data/'area_checks.json').read_text())
    rows=area['cutoff_areas']
    fig,ax=plt.subplots(figsize=(7.1,4.2))
    x=[r['delta'] for r in rows]
    y=[r['coefficient'] for r in rows]
    ax.plot(x,y,'o-',color='#156b8a',lw=2,ms=5,label=r'$V_\delta/\pi$')
    ax.axhline(CONSTANT,color='#b65335',ls='--',lw=1.5,
               label=r'$3\log 2-2=0.07944154\ldots$')
    ax.set_xscale('log');ax.invert_xaxis()
    ax.set_xlabel(r'Interior cutoff $\delta$ (decreasing toward zero)')
    ax.set_ylabel('Limiting amortization coefficient')
    ax.set_title('Finite interior workloads approach the sharp coefficient')
    ax.grid(alpha=.18);ax.legend(frameon=False,fontsize=10)
    save(fig,output/'cutoff_coefficients')


def two_density_figure(output):
    mesh=180
    w=np.array([[i/mesh,j/mesh,(mesh-i-j)/mesh]
                for i in range(1,mesh-1) for j in range(1,mesh-i)])
    x=w[:,1]+w[:,2]/2
    y=np.sqrt(3)*w[:,2]/2
    tri=mtri.Triangulation(x,y)
    rho=area_density(w)
    s=np.max(w+np.prod(w,axis=1)[:,None]/w,axis=1)
    densities=[rho/AREA,rho/(s*DIMENSION_AREA)]
    titles=[r'Asymptotic-rank cap: $\log\widetilde R\leq L$',
            r'Dimension cap: $\max(A,B,C)\leq N$']
    labels=[r'$d\mu=\rho(w)\,dw/V$',r'$d\mu_{\rm dim}=\rho(w)\,dw/(s(w)V_{\rm dim})$']
    fig,axes=plt.subplots(1,2,figsize=(10.4,4.7))
    for ax,values,title,label in zip(axes,densities,titles,labels):
        plot=ax.tripcolor(tri,values,shading='gouraud',cmap='viridis',vmin=0,vmax=3.7)
        ax.plot([0,1,.5,0],[0,0,np.sqrt(3)/2,0],color='#19324c',linewidth=1.2)
        ax.text(-.02,-.025,r'$w_1=1$',ha='right',va='top',fontsize=9)
        ax.text(1.02,-.025,r'$w_2=1$',ha='left',va='top',fontsize=9)
        ax.text(.5,np.sqrt(3)/2+.025,r'$w_3=1$',ha='center',va='bottom',fontsize=9)
        ax.text(.5,-.14,label,ha='center',va='center',fontsize=10)
        ax.set_title(title,fontsize=10,pad=20)
        ax.set_aspect('equal');ax.axis('off')
    fig.suptitle('Optimal matrix-shape distributions depend on the size budget',fontsize=13,y=.99)
    fig.subplots_adjust(left=.06,right=.86,top=.83,bottom=.13,wspace=.30)
    cax=fig.add_axes([.90,.23,.022,.52])
    bar=fig.colorbar(plot,cax=cax)
    bar.set_label(r'Probability density in coordinates $(w_1,w_2)$',fontsize=9)
    save(fig,output/'optimal_shape_densities')


def diagnostic_figure(data,output):
    path=data/'numerical_diagnostics.json'
    if not path.exists():
        return
    rows=json.loads(path.read_text())['rows']
    fig,ax=plt.subplots(figsize=(7.1,4.5))
    colors=['#156b8a','#b65335','#58823d','#765799']
    for color,delta in zip(colors,sorted(set(r['delta'] for r in rows),reverse=True)):
        selected=sorted((r for r in rows if r['delta']==delta),key=lambda r:r['L'])
        ax.plot([r['L'] for r in selected],
                [r['scaled_candidate_max_response'] for r in selected],
                'o-',color=color,lw=1.7,ms=4,label=rf'$\delta={delta:g}$')
    ax.axhline(1,color='#253746',ls='--',lw=1.2,label='Predicted limit')
    ax.set_xscale('log',base=2)
    ax.set_xlabel(r'Log-rank cap $L$')
    ax.set_ylabel(r'Largest response found, multiplied by $LV_\delta/\pi$')
    ax.set_title('Numerical check of Gaussian localization')
    ax.grid(alpha=.18);ax.legend(frameon=False,fontsize=9,ncol=2)
    fig.text(.5,.015,'Finite price search and local optimization; no global-maximum certificate.',
             ha='center',fontsize=8,color='#555555')
    fig.subplots_adjust(bottom=.17)
    save(fig,output/'gaussian_response_diagnostic')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data-dir',type=Path,default=Path(__file__).resolve().parents[1]/'verification'/'tensor')
    parser.add_argument('--output-dir',type=Path,default=Path(__file__).resolve().parents[1]/'figures')
    args=parser.parse_args()
    args.output_dir.mkdir(parents=True,exist_ok=True)
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,
                         'axes.spines.top':False,'axes.spines.right':False,
                         'pdf.fonttype':42,'ps.fonttype':42})
    density_figure(args.output_dir)
    two_density_figure(args.output_dir)
    cutoff_figure(args.data_dir,args.output_dir)
    diagnostic_figure(args.data_dir,args.output_dir)
    print(f'Figures written to {args.output_dir}.')


if __name__=='__main__':
    main()
