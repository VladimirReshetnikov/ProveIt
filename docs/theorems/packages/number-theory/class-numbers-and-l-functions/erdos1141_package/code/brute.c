/* direct check of the definition for all n <= N */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
static u64 gcd(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
int main(int c,char**v){ u64 N=strtoull(v[1],0,10); char*s=calloc(N+1,1); /* s[i]=1 composite */
  s[0]=s[1]=1; for(u64 i=2;i*i<=N;i++)if(!s[i])for(u64 j=i*i;j<=N;j+=i)s[j]=1;
  int cnt=0; for(u64 n=1;n<=N;n++){ int ok=1; for(u64 k=1;k*k<n;k++){ if(gcd(k,n)!=1)continue; if(s[n-k*k]){ok=0;break;} }
    if(ok){printf("%llu ",n);cnt++;} } printf("\ncount=%d up to %llu\n",cnt,N); return 0; }
