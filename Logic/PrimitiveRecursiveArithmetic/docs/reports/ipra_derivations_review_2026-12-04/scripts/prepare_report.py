#!/usr/bin/env python3
"""Generate source links, report tables, and exact data figures from the review evidence."""
from pathlib import Path
import collections,csv,datetime as dt,hashlib,json,sys
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch,FancyArrowPatch
from _snapshot import PIN, require_snapshot

ROOT=Path(__file__).resolve().parents[1]
REPO=require_snapshot(Path(sys.argv[1]))
P='Logic/PrimitiveRecursiveArithmetic/'
D=P+'Derivations/'
L=D+'Lean/IPRADerivations/'
sources=[]
def add(key,title,path,lines=''):
    f=REPO/path
    if not f.is_file():raise FileNotFoundError(path)
    sources.append({'id':key,'title':title,'path':path,'lines':lines,
                    'url':f'https://github.com/VladimirReshetnikov/ProveIt/blob/{PIN}/{path}',
                    'sha256':hashlib.sha256(f.read_bytes()).hexdigest()})
def module(key,title,basename,lines=''):
    matches=list((REPO/L).rglob(basename+'.lean'))
    if len(matches)!=1:raise ValueError((basename,matches))
    add(key,title,matches[0].relative_to(REPO).as_posix(),lines)
for key,title,path in [
 ('parent','Parent iPRA project overview',P+'README.md'),
 ('readme','Derivations architecture and module index',D+'README.md'),
 ('progress','Packet progress and verification records',D+'PROGRESS.md'),
 ('fiber','FIBER source-claim ledger',D+'FIBER-CLAIMS.md'),
 ('finite','Finite-demand source-claim ledger',D+'FINITE-DEMAND-CLAIMS.md'),
 ('minkowski','Minkowski source-claim ledger',D+'MINKOWSKI-CLAIMS.md'),
 ('number','Number-theory survey ledger',D+'NUMBER-THEORY-CLAIMS.md'),
 ('gamma','Gamma source-claim ledger',D+'GAMMA-CLAIMS.md'),
 ('grh','GRH formalization ledger',D+'GRH-CLAIMS.md'),
 ('docs','Historical proof-packet index',P+'docs/proofs/README.md'),
 ('grhreport','Integrated GRH translation report overview',P+'docs/grh_ipra_translation/README.md'),
 ('grhstatus','GRH translation status and missing uniform estimates',P+'docs/grh_ipra_translation/chapters/status.tex'),
 ('grhtarget','GRH literal target and semantic interpretation',P+'docs/grh_ipra_translation/chapters/target.tex'),
 ('grhverify','GRH document replay runner',P+'docs/grh_ipra_translation/verify.py'),
 ('obligations','Integrated report obligation table',P+'docs/grh_ipra_translation/provenance/obligations.tsv'),
 ('concise','ConciseIPRA systems and checker project',P+'ConciseIPRA/README.md'),
 ('pr','Primitive-recursive syntax and the PRAAx axioms',P+'ConciseIPRA/Lean/ConciseIPRA/PR.lean'),
 ('deduction','Intuitionistic natural-deduction calculus',P+'ConciseIPRA/Lean/ConciseIPRA/Deduction.lean'),
 ('native','Ordinary/native bi-interpretation',P+'ConciseIPRA/Lean/ConciseIPRA/NativeBiInterpretation.lean'),
 ('bridge','Foundation/ConciseIPRA bridge overview',P+'Bridge/README.md'),
 ('plan','Shared iPRA unification plan',P+'UNIFICATION-PLAN.md'),
 ('receipts','Endpoint and historical replay receipts',P+'ENDPOINTS.md'),
 ('lake','Root Lake manifest and opt-in derivation library','lakefile.toml'),
 ('complexity','Historical complexity-atlas status',P+'docs/proofs/foundations/ipra_complexity_atlas_2026-11-22/README.md'),
 ('nestedsource','Original nested-name source statement',P+'docs/proofs/foundations/ipra_finite_use_framework_2026-11-15_v2/sections/09_compactness.tex'),
 ('barnessource','Original Barnes product cutoff',P+'docs/proofs/analysis/barnes_g_ipra_2026-11-16/paper/sections/03_canonical_product.tex'),
 ('fibersource','Original complex-root labeling statement',P+'docs/proofs/foundations/fiber_ipra_2026-11-16/paper/sections/08_algebra.tex')]: add(key,title,path)
for key,title,base in [
 ('audit','Automatic imported-library axiom audit','Axioms'),
 ('basic','Core arithmetic and quantifier-free induction','Basic'),
 ('quotient','Terms modulo object-provable equality','Quotient'),
 ('tactic','Reflection and polynomial automation','Tactic'),
 ('evaluation','Numeral evaluation and proof generation','Evaluation'),
 ('universal','Universal evaluator obstruction','UniversalEvaluatorObstruction'),
 ('bounded','Bounded syntax and reflection','BoundedSyntax'),
 ('parameter','Actual changing-parameter recursive program','ParameterChangingRecursion'),
 ('minkowskicode','Minkowski certificate extraction','MinkowskiCertificate'),
 ('foursquares','Witnessed four-square theorem','FourSquares'),
 ('pell','Uniform bounded Pell existence','PellExistence'),
 ('qr','Assembled quadratic reciprocity','QuadraticReciprocity'),
 ('ch','Cayley-Hamilton at arbitrary fixed size','CayleyHamiltonGeneral'),
 ('desargues','Nondegenerate internal Desargues geometry','DesarguesInternal'),
 ('ramsey17','Three-color Ramsey upper bound at seventeen','RamseySeventeen'),
 ('ramsey16','Greenwood-Gleason coloring on sixteen vertices','RamseySixteen'),
 ('dyadic','Finite-horizon dyadic strong-law bound','DyadicTheorem'),
 ('brouwer','Contract-based interval Brouwer assembly','BrouwerIntervalMain'),
 ('siegel','Runge-family arithmetic classification','Siegel'),
 ('siegelpoints','Runge-family point completion','SiegelPoints'),
 ('morley','Integer Morley polynomial certificates','MorleyCertificate'),
 ('names','Independent-observation name equivalence','GaussianNameEquivalence'),
 ('mellin','Original named Gamma-zeta Mellin identity','GaussianGammaZetaNamedMellin'),
 ('bohr','Literal Bohr-Mollerup uniqueness brackets','GaussianBohrMollerupLiteralUniqueness'),
 ('minimum','Positive Gamma minimum attainment uniqueness','GaussianGammaMinimumGlobalUniqueness'),
 ('hypotheses','Literal RH, GRH and ERH arithmetic sentences','Hypotheses'),
 ('factor','Closed degree budget and conditional ratio receiver','FactorBudget'),
 ('rootcount','First-layer root-degree/gcd identity','RootCount'),
 ('harmonic','Bounded harmonic verifier and remaining uniform premise','ComparatorHarmonicLogTransfer'),
 ('numerals','Reflection of bounded facts at fixed numerals','StandardBoundedNumerals'),
 ('quartic','Conditional standard-model quartic prime-power bound','QuarticOneSidedPrimeBound'),
 ('leftkernel','Latest left-kernel bin and cell inequalities','RetainedLeftKernelBinBounds')]: module(key,title,base)

def esc(s):
    return ''.join({'\\':r'\textbackslash{}','&':r'\&','%':r'\%','$':r'\$','#':r'\#','_':r'\_','{':r'\{','}':r'\}','~':r'\textasciitilde{}','^':r'\textasciicircum{}'}.get(c,c) for c in str(s))
(ROOT/'evidence/source_references.json').write_text(json.dumps(sources,indent=2)+'\n')
parts=[r'\clearpage',r'\renewcommand{\refname}{Sources at the pinned revision}',r'\begin{thebibliography}{99}',r'\phantomsection',r'\addcontentsline{toc}{section}{Sources at the pinned revision}']
for s in sources:
    parts.append(r'\bibitem{'+s['id']+'} '+esc(s['title'])+'. '+r'\href{'+s['url']+'}{'+r'\nolinkurl{'+s['path']+'}}'+'.')
for key,title,files in [
    ('inventory','Independent static inventories at the reviewed revision',
     'evidence/source_metrics.json, evidence/source_inventory.csv, evidence/declaration_inventory.csv, evidence/docs_packet_inventory.csv; scripts/audit_snapshot.py and scripts/inventory_docs.py'),
    ('history','Independent Git-history exports and curated milestones',
     'evidence/history_summary.json, evidence/derivations_full_history.csv, evidence/derivations_first_parent_daily_inventory.csv, evidence/history_milestones.csv; scripts/capture_history.py'),
    ('replay','Independent default GRH document replay',
     'evidence/grh_doc_replay.log and evidence/grh_doc_replay_result.json; scripts/replay_docs.py'),
    ('corrections','Exact witnesses for repository-documented source corrections',
     'evidence/correction_checks.json; scripts/check_corrections.py')]:
    parts.append(r'\bibitem{'+key+'} '+esc(title)+'. Included in this review archive: '+r'\nolinkurl{'+files+'}'+'.')
parts.append(r'\end{thebibliography}')
(ROOT/'sources.tex').write_text('\n'.join(parts)+'\n')

metrics=json.loads((ROOT/'evidence/source_metrics.json').read_text())
parts=[r'\begin{center}\small\renewcommand{\arraystretch}{1.05}',r'\begin{tabular}{L{0.35\textwidth}rrr}',r'\toprule Area & Files & Source lines & Declaration starts\\\midrule']
for area,v in metrics['areas'].items():
    parts.append(esc(area)+f" & {v['files']:,} & {v['lines']:,} & {v['declaration_starts']:,}"+r'\\')
parts.extend([r'\midrule Total'+f" & {metrics['lean_files']:,} & {metrics['source_lines']:,} & {metrics['declaration_starts']:,}"+r'\\\bottomrule',r'\end{tabular}\end{center}'])
(ROOT/'tables/source_inventory.tex').write_text('\n'.join(parts)+'\n')

packets=list(csv.DictReader((ROOT/'evidence/docs_packet_inventory.csv').open()))
parts=[r'\small',r'\begin{longtable}{L{0.73\textwidth}rr}',r'\toprule Historical packet & Files & Indexed\\\midrule\endhead']
last=None
for p in packets:
    area,name=p['packet'].split('/',1)
    if area!=last:
        parts.append(r'\addlinespace\multicolumn{3}{l}{\textbf{'+esc(area)+r'}}\\')
        last=area
    mapped='Yes' if int(p['current_readme_rows']) else 'No'
    parts.append(r'\path{'+name+'} & '+p['placed']+' & '+mapped+r'\\')
parts.extend([r'\bottomrule\end{longtable}',r'\normalsize'])
(ROOT/'tables/packet_inventory.tex').write_text('\n'.join(parts)+'\n')

milestones=list(csv.DictReader((ROOT/'evidence/history_milestones.csv').open()))
from zoneinfo import ZoneInfo
parts=[r'\small',r'\begin{longtable}{L{0.12\textwidth}L{0.18\textwidth}L{0.62\textwidth}}',r'\toprule Date (PST) & Commit & Substantive change\\\midrule\endhead']
for m in milestones:
    day=dt.datetime.fromisoformat(m['committer_date'].replace('Z','+00:00')).astimezone(ZoneInfo('America/Los_Angeles')).strftime('%b %d')
    parts.append(day+r' & \href{'+m['url']+'}{'+m['sha'][:12]+'} & '+esc(m['assessment'])+r'\\\addlinespace')
parts.extend([r'\bottomrule\end{longtable}',r'\normalsize'])
(ROOT/'tables/milestones.tex').write_text('\n'.join(parts)+'\n')

plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'axes.spines.top':False,'axes.spines.right':False,'pdf.fonttype':42})
hist=list(csv.DictReader((ROOT/'evidence/derivations_first_parent_daily_inventory.csv').open()))
x=[dt.datetime.fromisoformat(h['date']) for h in hist];y=[int(h['lean_files']) for h in hist]
fig,ax=plt.subplots(figsize=(8,3.5),layout='constrained')
ax.plot(x,y,color='#007c83',lw=2.5,marker='o',ms=4)
ax.set_ylabel('Lean source files');ax.set_ylim(0,7300)
ax.grid(axis='y',alpha=.22)
ticks=[dt.datetime(2026,11,d) for d in [15,20,25,30]]+[dt.datetime(2026,12,4)]
ax.set_xticks(ticks,[t.strftime('%b %d') for t in ticks])
ax.axvline(dt.datetime(2026,11,30),color='#8795a4',ls='--',lw=1)
ax.text(dt.datetime(2026,11,30),1800,'Native GRH\nlibrary effort',ha='center',va='center',fontsize=9,bbox=dict(facecolor='white',edgecolor='none',pad=4))
ax.annotate('6,782',xy=(x[-1],y[-1]),xytext=(-8,10),textcoords='offset points',ha='right',weight='bold',color='#172e46')
fig.savefig(ROOT/'figures/source_growth.pdf');fig.savefig(ROOT/'figures/source_growth.png',dpi=180);plt.close(fig)

fig,ax=plt.subplots(figsize=(8,5.2));ax.axis('off');ax.set_xlim(0,10);ax.set_ylim(0,6.4)
def box(x,y,w,h,txt,face='#eef6f6',edge='#007c83',size=10):
    ax.add_patch(FancyBboxPatch((x,y),w,h,boxstyle='round,pad=.07',facecolor=face,edgecolor=edge,lw=1.2))
    ax.text(x+w/2,y+h/2,txt,ha='center',va='center',fontsize=size,color='#172e46',linespacing=1.4)
def arr(a,b,style='-',color='#536471'):
    ax.add_patch(FancyArrowPatch(a,b,arrowstyle='-|>',mutation_scale=12,lw=1.3,color=color,linestyle=style))
box(.4,4.9,3.6,1,'Finite arithmetic, factor degree,\nfirst-layer counts and cutoffs')
box(6,4.9,3.6,1,'Conditional analytic estimates\nand finite certificate verifiers')
box(3,2.8,4,1.15,'Uniform iPRA proof that the\nsmall-divisor harmonic check\naccepts above both cutoffs',face='#fff4e8',edge='#ae6b25')
box(3,0.5,4,1.05,'Closed derivation of\nRiemannIPRA.GRH',face='#fff4e8',edge='#ae6b25')
arr((3.8,4.9),(4.2,3.95));arr((6.2,4.9),(5.8,3.95),style='--',color='#ae6b25')
arr((5,2.8),(5,1.55))
ax.text(5.05,2.15,'Verified receiver',ha='left',fontsize=9,color='#007c83')
ax.text(7.35,4.1,'Uniform production /\ninternal transfer open',ha='center',fontsize=9,color='#8e4e13')
ax.text(5,.05,'Orange boxes are open goals at the reviewed snapshot.',ha='center',fontsize=9,color='#8e4e13')
fig.savefig(ROOT/'figures/grh_boundary.pdf',bbox_inches='tight');fig.savefig(ROOT/'figures/grh_boundary.png',bbox_inches='tight',dpi=180);plt.close(fig)
print(json.dumps({'sources':len(sources),'packets':len(packets),'milestones':len(milestones)}))
