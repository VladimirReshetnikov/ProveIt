// Candidates x=|D| <= B, -x = 0,1 mod 4, such that no prime p <= 47 with 4p^4 < x splits in Q(sqrt(-x)).
// (If Cl has exponent dividing 4 and p splits then a^2 + x b^2 = 4 p^4 with b != 0, so x <= 4p^4.)
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
int main(int argc,char**argv){
  ll B=atoll(argv[1]); int P[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47}; int np=14;
  static char qr[14][64];
  for(int i=0;i<np;i++){ for(int a=1;a<P[i];a++) qr[i][(a*a)%P[i]]=1; }
  for(ll x=3;x<=B;x++){
    int r=x&3; if(r!=3 && r!=0) continue;            // D=-x = 1 or 0 mod 4
    if(x>64 && (x&7)==7) continue;                   // 2 splits iff D = 1 mod 8
    int ok=1;
    for(int i=0;i<np && ok;i++){ ll p=P[i]; if(4*p*p*p*p>=x) break; int d=(int)((p-(x%p))%p); if(d && qr[i][d]) ok=0; }
    if(ok) printf("%lld\n",x);
  }
  return 0;
}
