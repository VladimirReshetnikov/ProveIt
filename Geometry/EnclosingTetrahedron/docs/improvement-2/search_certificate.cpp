// Reduced branch-and-bound (9 free variables).  Indices 0,1,2 are the three deepest caps, index 3 = m is a
// shallowest one (a_m = min a), whose contact point is never used.
// Free variables: a[0..2]; xi[l][i] for l,i in {0,1,2}, l!=i  (order: v=3+2*l+k, k-th index of {0,1,2}\{l}).
// Derived: xi[l][3] = 1 + a_l - xi[l][i] - xi[l][k].
// Necessary conditions used (r < R assumed):  a_0>=a_1>=a_2>=0 (symmetry), a_0+a_1+a_2 >= 3/2,
//   a_0+a_1+a_2 < R-1 (else r>=L>=R),  -a_i <= xi[l][i] <= 1 (i<3),  -a_2 <= xi[l][3] <= 1.
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
typedef double D;
static D TAU, RLm1; static int NOPT=7, MAXDEPTH=120; static long MAXLEAF=0;
struct Box{ D lo[9], hi[9]; };
static inline int fidx(int l,int i){ int k=(i<l)?i:i-1; return 3+2*l+k; }   // i in {0,1,2}\{l}
static vector<unsigned short> cert; static long nleaf=0,ninf=0,nL=0,nS=0,nunres=0;
struct Ext{ D alo[3],ahi[3]; D xlo[3][4],xhi[3][4]; };
static int contract(Box&b,Ext&e){
  for(int pass=0;pass<3;pass++){
    for(int l=0;l<3;l++){ if(b.lo[l]<0) b.lo[l]=0; }
    // sorted a_0>=a_1>=a_2
    if(b.hi[1]>b.hi[0]) b.hi[1]=b.hi[0]; if(b.hi[2]>b.hi[1]) b.hi[2]=b.hi[1];
    if(b.lo[1]<b.lo[2]) b.lo[1]=b.lo[2]; if(b.lo[0]<b.lo[1]) b.lo[0]=b.lo[1];
    // sum >= 3/2
    { D shi=b.hi[0]+b.hi[1]+b.hi[2]; for(int l=0;l<3;l++){ D nl=1.5-(shi-b.hi[l]); if(b.lo[l]<nl) b.lo[l]=nl; } }
    for(int l=0;l<3;l++)for(int i=0;i<3;i++) if(i!=l){ int v=fidx(l,i);
      if(b.hi[v]>1) b.hi[v]=1;
      if(b.lo[v]<-b.hi[i]) b.lo[v]=-b.hi[i];
      if(b.lo[i]<-b.hi[v]) b.lo[i]=-b.hi[v]; }
    // derived xi[l][3] in [-a_2, 1]:  1 + a_l - s in [-a2hi, 1]  =>  s >= a_l,  s <= 1 + a_l + a_2
    for(int l=0;l<3;l++){ int v0=3+2*l, v1=v0+1;
      // s = x0+x1 >= a_l.lo ; s <= 1 + a_l.hi + a_2.hi
      D up=1+b.hi[l]+b.hi[2];
      if(b.lo[v0]<b.lo[l]-b.hi[v1]) b.lo[v0]=b.lo[l]-b.hi[v1];
      if(b.lo[v1]<b.lo[l]-b.hi[v0]) b.lo[v1]=b.lo[l]-b.hi[v0];
      if(b.hi[v0]>up-b.lo[v1]) b.hi[v0]=up-b.lo[v1];
      if(b.hi[v1]>up-b.lo[v0]) b.hi[v1]=up-b.lo[v0];
      if(b.hi[l]>b.hi[v0]+b.hi[v1]) b.hi[l]=b.hi[v0]+b.hi[v1];
    }
    for(int v=0;v<9;v++) if(b.lo[v]>b.hi[v]) return 1;
  }
  if(b.lo[0]+b.lo[1]+b.lo[2]>=RLm1) return 2;
  for(int l=0;l<3;l++){ e.alo[l]=b.lo[l]; e.ahi[l]=b.hi[l]; }
  for(int l=0;l<3;l++){ D slo=0,shi=0; for(int i=0;i<3;i++) if(i!=l){ int v=fidx(l,i); e.xlo[l][i]=b.lo[v]; e.xhi[l][i]=b.hi[v]; slo+=b.lo[v]; shi+=b.hi[v]; }
    D dl=1+b.lo[l]-shi, dh=1+b.hi[l]-slo; if(dl<-b.hi[2]) dl=-b.hi[2]; if(dh>1) dh=1; e.xlo[l][3]=dl; e.xhi[l][3]=dh;
    e.xlo[l][l]=-b.hi[l]; e.xhi[l][l]=-b.lo[l]; }
  return 0;
}
// point options for role x (x in 0..3): o=0 contact c_x (x<3 only); o=1..3 vertex v_w, w=k-th index != x; o=4..6 midpoint (c_x+v_w)/2 (x<3 only)
static inline int othv(int x,int k){ return k<x?k:k+1; }
static inline void zrange(const Ext&e,int x,int o,int y,D&lo,D&hi){
  if(o>=1&&o<=3){ int w=othv(x,o-1); lo=hi=(w==y)?1.0:0.0; return; }
  D clo=e.xlo[x][y], chi=e.xhi[x][y];
  if(o==0){ lo=clo; hi=chi; return; }
  int w=othv(x,o-4); D ee=(w==y)?1.0:0.0; lo=(clo+ee)/2; hi=(chi+ee)/2;
}
// strategy code: m (special vertex 0..3) * NOPT^3 + options for the three triangle roles in increasing index order
static inline D stratLB(const Ext&e,int m,int o0,int o1,int o2){
  int t[3],c=0; for(int i=0;i<4;i++) if(i!=m) t[c++]=i; int o[3]={o0,o1,o2};
  for(int x=0;x<3;x++) if(t[x]==3 && !(o[x]>=1&&o[x]<=3)) return -1;   // contact of index 3 is not available
  D G[3][3];
  for(int x=0;x<3;x++)for(int y=0;y<3;y++) if(x!=y){ D lo,hi,dlo,dhi; zrange(e,t[x],o[x],t[y],lo,hi); zrange(e,t[y],o[y],t[y],dlo,dhi);
      D g=lo-dhi; if(g<0) return -1; G[x][y]=g; }
  return G[0][1]*G[1][2]*G[2][0]+G[0][2]*G[2][1]*G[1][0];
}

static const int TOPK=10; static D WFRAC=0.5;
struct Top{ int s[TOPK]; D v[TOPK]; int n; };
static inline D evalS(const Ext&e,int s){ int N3=NOPT*NOPT*NOPT; int m=s/N3, r=s%N3; return stratLB(e,m,r/(NOPT*NOPT),(r/NOPT)%NOPT,r%NOPT); }
static int scanAll(const Ext&e,Top&top){
  int N3=NOPT*NOPT*NOPT; top.n=0;
  for(int m=3;m>=0;m--)for(int r=0;r<N3;r++){ D v=stratLB(e,m,r/(NOPT*NOPT),(r/NOPT)%NOPT,r%NOPT);
    if(v>=TAU+1e-9) return m*N3+r;
    if(v<=0) continue;
    if(top.n<TOPK){ top.s[top.n]=m*N3+r; top.v[top.n]=v; top.n++; }
    else { int w=0; for(int t=1;t<TOPK;t++) if(top.v[t]<top.v[w]) w=t; if(v>top.v[w]){ top.s[w]=m*N3+r; top.v[w]=v; } } }
  return -1;
}
static void rec(Box b,int depth,const Top*ptop){
  if(MAXLEAF && nleaf>MAXLEAF) return;
  Ext e; int c=contract(b,e);
  if(c==1){ cert.push_back(60000); nleaf++; ninf++; return; }
  if(c==2){ cert.push_back(60001); nleaf++; nL++; return; }
  if(ptop){ for(int t=0;t<ptop->n;t++){ if(evalS(e,ptop->s[t])>=TAU+1e-9){ cert.push_back(1000+ptop->s[t]); nleaf++; nS++; return; } } }
  Top top; int s=scanAll(e,top);
  if(s>=0){ cert.push_back(1000+s); nleaf++; nS++; return; }
  if(depth>=MAXDEPTH){ cert.push_back(65000); nleaf++; nunres++; return; }
  // strong branching on the top strategies
  int bv=-1; D bscore=-1e300, bw=-1; D mw=0; for(int v=0;v<9;v++){ D w=b.hi[v]-b.lo[v]; if(w>mw) mw=w; }
  for(int v=0;v<9;v++){ D w=b.hi[v]-b.lo[v]; if(w<WFRAC*mw) continue; D mid=(b.lo[v]+b.hi[v])/2; D sc=1e300;
    for(int side=0;side<2;side++){ Box bb=b; if(side==0) bb.hi[v]=mid; else bb.lo[v]=mid; Ext ee; int cc=contract(bb,ee); D best;
      if(cc!=0) best=1e300; else { best=0; for(int t=0;t<top.n;t++){ D x=evalS(ee,top.s[t]); if(x>best) best=x; } }
      if(best<sc) sc=best; }
    if(sc>bscore+1e-12 || (sc>bscore-1e-12 && w>bw)){ bscore=sc; bv=v; bw=w; } }
  if(top.n==0 || bscore<=0){ bv=0; bw=-1; for(int v=0;v<9;v++){ D w=b.hi[v]-b.lo[v]; if(w>bw){bw=w;bv=v;} } }
  cert.push_back((unsigned short)bv);
  D mid=(b.lo[bv]+b.hi[bv])/2; Box b1=b,b2=b; b1.hi[bv]=mid; b2.lo[bv]=mid;
  rec(b1,depth+1,&top); rec(b2,depth+1,&top);
}
int main(int argc,char**argv){
  // usage: bnb tau_num tau_den rl_num rl_den NOPT MAXDEPTH MAXLEAF outfile [WFRAC]
  if(argc<9){ fprintf(stderr,"usage: %s tau_num tau_den rl_num rl_den NOPT MAXDEPTH MAXLEAF outfile [WFRAC]\n",argv[0]); return 2; }
  long long tn=atoll(argv[1]), td=atoll(argv[2]), rn=atoll(argv[3]), rd=atoll(argv[4]);
  TAU=(D)tn/(D)td; RLm1=(D)rn/(D)rd; NOPT=atoi(argv[5]); MAXDEPTH=atoi(argv[6]); MAXLEAF=atol(argv[7]); if(argc>9) WFRAC=atof(argv[9]);
  Box b; for(int l=0;l<3;l++){ b.lo[l]=0; b.hi[l]=4; } for(int v=3;v<9;v++){ b.lo[v]=-4; b.hi[v]=4; }
  rec(b,0,nullptr);
  fprintf(stderr,"DONE leaves %ld inf %ld L %ld S %ld unres %ld certwords %zu\n",nleaf,ninf,nL,nS,nunres,cert.size());
  if(nunres==0 && !(MAXLEAF && nleaf>MAXLEAF)){ FILE*f=fopen(argv[8],"wb"); long long hdr[6]={tn,td,rn,rd,(long long)NOPT,(long long)cert.size()};
    fwrite("TETCERT1",1,8,f); fwrite(hdr,8,6,f); fwrite(cert.data(),2,cert.size(),f); fclose(f); }
  return 0;
}
