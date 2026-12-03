from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator
base=Path(__file__).resolve().parents[1]
fig, axs=plt.subplots(1,2,figsize=(10,3.7),layout='constrained')
rho=np.linspace(0,1,401)
axs[0].plot(rho,2+rho*rho/4,linewidth=2.4,label='Folded syndrome / verifier upper')
axs[0].axhline(2.25,linestyle='--',linewidth=1.4,color='0.4',label='Full multiplication')
axs[0].set(xlabel=r'Rank exponent $\rho$',ylabel='Arithmetic exponent',xlim=(0,1),ylim=(1.99,2.27),title='Square factors')
axs[0].grid(alpha=.25); axs[0].legend(loc='upper left',fontsize=8)
k=np.linspace(.01,1.3,350); r=np.linspace(0,1,300); K,R=np.meshgrid(k,r)
E=np.maximum(2,np.where(R>=2*K,1+R,1+K+R**2/(4*K)))
im=axs[1].contourf(K,R,E,levels=np.linspace(2,2.5,21),cmap='viridis',extend='max')
kedge=np.linspace(.5,1,300); axs[1].plot(kedge,2*np.sqrt(kedge*(1-kedge)),color='white',linewidth=2)
axs[1].text(.08,.47,'Quadratic\nregion',color='white',ha='left',fontsize=10)
axs[1].set(xlabel=r'Inner-dimension exponent $\kappa$',ylabel=r'Rank exponent $\rho$',xlim=(0,1.3),ylim=(0,1),title='Rectangular factors')
fig.colorbar(im,ax=axs[1],label='Exponent',shrink=.9)
fig.savefig(base/'figures/phase.pdf',bbox_inches='tight'); fig.savefig(base/'figures/phase.png',dpi=180,bbox_inches='tight')
