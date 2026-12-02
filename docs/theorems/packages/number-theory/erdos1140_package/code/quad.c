/* S_a = { n >= 2 : n - a x^2 is prime for every integer x >= 0 with a x^2 < n }.
   usage: quad a N [brute]     prints S_a intersected with [2, N].
   Without "brute": integers n <= F = 900a+100 are tested against the definition; above F the
   program uses two necessary conditions for n in S_a, n > F:
     (i)  n is an odd prime, and if a is odd then n - a is even and > 2, so there is no such n;
     (ii) for every odd prime p <= 59 with p not dividing a:  n mod p != 0 and
          n != a x^2 (mod p) for 1 <= x <= (p-1)/2   (else p | n - a x^2 and n - a x^2 > p).
   It enumerates the residue classes allowed by (ii) by depth-first search and tests every
   surviving integer against the definition.  With "brute" every n <= N is tested directly. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
#define NP 16
static const int PR0[NP]={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59};
static int PR[NP], np; static u64 allowed[NP]; static u64 Mlev[NP+1]; static int Minv[NP]; static int deep;
static u64 A, N, F; static u64 nodes=0, tests=0;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime(u64 n){
  if(n<2)return 0; static const int sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%sp[i]==0)return n==(u64)sp[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){u64 a=sp[i];u64 x=powmod(a,d,n);if(x==1||x==n-1)continue;int c=1;
    for(int r=1;r<s;r++){x=mulmod(x,x,n);if(x==n-1){c=0;break;}} if(c)return 0;}
  return 1; }   /* the first twelve primes as bases: a primality proof below 3.18e23 */
static int inS(u64 n){ tests++; for(u64 x=0;A*x*x<n;x++) if(!isprime(n-A*x*x)) return 0; return 1; }
static void leaf(u64 n,int i){
  for(;i<np;i++){ if(!((allowed[i]>>(n%PR[i]))&1)) return; }
  if(n>F && n<=N && inS(n)) printf("%llu ",n); }
static void dfs(u64 r,int i){
  nodes++;
  if(i>=deep){ leaf(r,i); return; }
  int p=PR[i]; u64 M=Mlev[i]; int rm=(int)(r%p);
  for(int a=1;a<p;a++){ if(!((allowed[i]>>a)&1)) continue;
    int t=((a-rm)%p+p)%p; t=(t*Minv[i])%p; u64 r2=r+M*(u64)t; if(r2>N) continue; dfs(r2,i+1); } }
int main(int argc,char**argv){
  A=strtoull(argv[1],0,10); N=strtoull(argv[2],0,10); int brute=argc>3;
  F=brute? N : 900*A+100; if(F>N)F=N;
  for(u64 n=2;n<=F;n++) if(inS(n)) printf("%llu ",n);
  if(!brute && N>F && A%2==0){
    np=0; for(int j=0;j<NP;j++){ int p=PR0[j]; if(A%p==0) continue; u64 m=0;
      for(int r=1;r<p;r++) m|=1ull<<r;
      for(int x=1;x<=(p-1)/2;x++) m&=~(1ull<<((A%p)*x*x%p));
      PR[np]=p; allowed[np]=m; np++; }
    Mlev[0]=2; deep=0;
    for(int i=0;i<np;i++){ Mlev[i+1]=Mlev[i]*PR[i]; int p=PR[i]; int mm=(int)(Mlev[i]%p),inv=1;
      while((mm*inv)%p!=1)inv++; Minv[i]=inv; if(Mlev[i]<=N)deep=i+1; else break; }
    dfs(1,0); }
  printf("| a=%llu N=%llu F=%llu nodes=%llu tests=%llu\n",A,N,F,nodes,tests); return 0; }
