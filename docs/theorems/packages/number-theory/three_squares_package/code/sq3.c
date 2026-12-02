/* For every n <= N decide by exhaustive search whether n = x^2+y^2+z^2 with x,y,z >= 1, and
   compare with the predicted exceptional set
      E = { 4^a (8b+7) } u { 4^a t : t in {1,2,5,10,13,25,37,58,85,130} }.
   Integers 4^a(8b+7) are not sums of three squares and are skipped.  Prints every other n where
   search and prediction disagree (none expected) and summary counts.
   usage: sq3 N                                                                              */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
static unsigned char *S2;                       /* bit n set: n = y^2+z^2 with y,z >= 1 */
#define GET(n) ((S2[(n)>>3]>>((n)&7))&1)
#define SET(n) (S2[(n)>>3]|=1<<((n)&7))
int main(int c,char**v){ u64 N=strtoull(v[1],0,10); S2=calloc(N/8+1,1);
  for(u64 y=1;2*y*y<=N;y++) for(u64 z=y;y*y+z*z<=N;z++) SET(y*y+z*z);
  static const int T[10]={1,2,5,10,13,25,37,58,85,130};
  u64 nexc=0,bad=0,maxfirst=0;
  for(u64 n=1;n<=N;n++){
    u64 m=n; while(m%4==0) m/=4;
    if(m%8==7){ nexc++; continue; }       /* not a sum of three squares at all (Legendre) */
    int pred=1; for(int i=0;i<10;i++) if(m==(u64)T[i]) pred=0;
    int has=0; u64 x; for(x=1;x*x<n;x++) if(GET(n-x*x)){has=1;break;}
    if(has && x>maxfirst) maxfirst=x;
    if(!has) nexc++;
    if(has!=pred){ bad++; if(bad<50) printf("DISAGREE n=%llu search=%d predicted=%d\n",n,has,pred); } }
  printf("N=%llu  integers without a representation: %llu  disagreements: %llu  largest least-x needed: %llu\n",N,nexc,bad,maxfirst);
  return 0; }
