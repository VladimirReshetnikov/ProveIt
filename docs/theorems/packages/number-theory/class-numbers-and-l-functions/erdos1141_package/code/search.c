/* Exhaustive search for integers n in (FLOOR, N] with property
     P(n): n - k^2 is prime for every k >= 1 with gcd(k,n)=1 and k^2 < n.
   Method: depth-first search over the residues of n modulo 3,5,7,...; a residue class
   a (mod p), a != 0, is discarded when a = k^2 (mod p) for some odd k <= KMAX all of whose
   prime factors are already known not to divide n (then p | n-k^2, n-k^2 > p, gcd(k,n)=1).
   This needs KMAX^2 + p_max < FLOOR and n even (P(n), n>3, forces n even since n-1 is prime).
   Every survivor is tested against the definition of P(n).
   usage: search N FLOOR KMAX [b3 [b5]]   b3, b5: restrict to n = b3 (mod 3), n = b5 (mod 5); -1 = no restriction  */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
#define NP 16
static const int PR[NP]={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59};
static u64 N, FLOORN; static int KMAX, BRANCH, BRANCH5;
static u64 *forb[NP];           /* forb[i][NDmask] : bitmask of forbidden residues mod PR[i] */
static u64 Mlev[NP+1]; static int Minv[NP]; static int deep;  /* levels with M <= N */
static u64 nodes=0, fullchecks=0, found=0;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime(u64 n){
  if(n<2)return 0; static const int sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%sp[i]==0)return n==(u64)sp[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){u64 a=sp[i];u64 x=powmod(a,d,n);if(x==1||x==n-1)continue;int c=1;
    for(int r=1;r<s;r++){x=mulmod(x,x,n);if(x==n-1){c=0;break;}} if(c)return 0;}
  return 1; }  /* bases 2..37: deterministic for n < 3.18e23 (Sorenson-Webster) */
static u64 gcd(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static int fullcheck(u64 n){          /* the definition of P(n) */
  fullchecks++;
  { static const int tp[]={61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397};
    u64 m=n-1; for(int i=0;i<61;i++) if(m%tp[i]==0 && m>(u64)tp[i]) return 0; }   /* k=1: n-1 composite */
  for(u64 k=1;k*k<n;k++){ if(gcd(k,n)!=1)continue; if(!isprime(n-k*k))return 0; }
  return 1; }
static void leaf(u64 n,int i,unsigned nd){   /* n is a single integer; continue filtering */
  for(;i<NP;i++){ int p=PR[i]; int a=(int)(n%p);
    if(a==0)continue;
    if((forb[i][nd]>>a)&1)return;
    nd|=1u<<i; }
  if(n>FLOORN && n<=N && fullcheck(n)){found++;printf("FOUND %llu\n",n);fflush(stdout);} }
static void dfs(u64 r,int i,unsigned nd){
  nodes++;
  if(i>=deep){ if(r==0)return; leaf(r,i,nd); return; }
  int p=PR[i]; u64 M=Mlev[i]; int rm=(int)(r%p); u64 f=forb[i][nd];
  for(int a=0;a<p;a++){
    if(i==0 && BRANCH>=0 && a!=BRANCH)continue;
    if(i==1 && BRANCH5>=0 && a!=BRANCH5)continue;
    unsigned nd2=nd;
    if(a!=0){ if((f>>a)&1)continue; nd2|=1u<<i; }
    int t=((a-rm)%p+p)%p; t=(t*Minv[i])%p;
    u64 r2=r+M*(u64)t; if(r2>N)continue;
    dfs(r2,i+1,nd2); } }
int main(int argc,char**argv){
  N=strtoull(argv[1],0,10); FLOORN=strtoull(argv[2],0,10); KMAX=atoi(argv[3]); BRANCH=argc>4?atoi(argv[4]):-1; BRANCH5=argc>5?atoi(argv[5]):-1;
  if((u64)KMAX*KMAX+PR[NP-1]>=FLOORN){fprintf(stderr,"KMAX too large for FLOOR\n");return 1;}
  /* factor masks of odd k <= KMAX over PR[] */
  int nk=0; static unsigned kmask[2000]; static int kval[2000]; static int ktop[2000];
  for(int k=1;k<=KMAX;k+=2){ int m=k; unsigned ms=0; int top=-1;
    for(int j=0;j<NP;j++) if(m%PR[j]==0){ms|=1u<<j; top=j; while(m%PR[j]==0)m/=PR[j];}
    if(m!=1)continue; kmask[nk]=ms; kval[nk]=k; ktop[nk]=top; nk++; }
  for(int i=0;i<NP;i++){ u64 sz=1ull<<i; forb[i]=calloc(sz,sizeof(u64)); int p=PR[i];
    for(int j=0;j<nk;j++){ if(ktop[j]>=i)continue; int sq=(int)((u64)kval[j]*kval[j]%p);
      unsigned ms=kmask[j];            /* add bit sq to every ND superset of ms */
      unsigned rest=((1u<<i)-1)&~ms; unsigned sub=rest;
      for(;;){ forb[i][ms|sub]|=1ull<<sq; if(sub==0)break; sub=(sub-1)&rest; } } }
  Mlev[0]=2; deep=0;
  for(int i=0;i<NP;i++){ Mlev[i+1]=Mlev[i]*PR[i]; int p=PR[i]; int mm=(int)(Mlev[i]%p),inv=1;
    while((mm*inv)%p!=1)inv++; Minv[i]=inv; if(Mlev[i]<=N)deep=i+1; else break; }
  dfs(0,0,0);
  printf("DONE N=%llu floor=%llu kmax=%d b3=%d b5=%d nodes=%llu fullchecks=%llu found=%llu\n",N,FLOORN,KMAX,BRANCH,BRANCH5,nodes,fullchecks,found);
  return 0; }
