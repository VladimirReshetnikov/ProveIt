// Sums of three distinct positive squares (and three distinct squares, zero allowed).
// usage: d3 N   -- lists all n <= N, 4 !| n, n != 7 mod 8, that are NOT such sums.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef long long ll;
static ll isq(ll v){ if(v<0) return -1; ll r=(ll)floor(sqrt((double)v)); while(r*r>v) r--; while((r+1)*(r+1)<=v) r++; return r*r==v? r : -1; }
int main(int argc,char**argv){
  ll N=atoll(argv[1]);
  uint8_t *c=calloc(N+1,1);            // c[k] = min(255, #{0<y<z : y^2+z^2=k})
  for(ll y=1;2*y*y<N;y++) for(ll z=y+1;y*y+z*z<=N;z++){ ll k=y*y+z*z; if(c[k]<255) c[k]++; }
  ll nP=0,nZ=0,maxP=0,maxZ=0,maxx=0;
  for(ll n=1;n<=N;n++){
    if(n%4==0||n%8==7) continue;
    int pos=0, zer=0; // pos: three distinct positive squares; zer: three distinct squares, zero allowed
    for(ll x=1;x*x<n;x++){
      ll k=n-x*x; int cnt=c[k];
      if(cnt){ ll w=isq(n-2*x*x); if(w>0 && w!=x) cnt--; }   // representation k=x^2+w^2 reuses x
      if(cnt>0){ pos=1; if(x>maxx) maxx=x; break; }
    }
    if(pos) continue;
    if(c[n]) zer=1;                    // 0^2+y^2+z^2, 0<y<z
    nP++; maxP=n; printf("P %lld\n",n);
    if(!zer){ nZ++; maxZ=n; printf("Z %lld\n",n); }
  }
  printf("# N=%lld  not three distinct positive squares: %lld (max %lld)  not three distinct squares: %lld (max %lld)  largest least-x: %lld\n",N,nP,maxP,nZ,maxZ,maxx);
  return 0;
}
