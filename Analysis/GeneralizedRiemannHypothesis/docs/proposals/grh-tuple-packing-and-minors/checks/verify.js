"use strict";
// Run with Node 18+ or any standards-compliant JavaScript engine.
// Counts tuples by their actual generated subgroup (dynamic programming).
function gcd(a,b) { return b === 0n ? a : gcd(b,a%b); }
function key(elements) { return [...elements].sort((a,b)=>a-b).join(","); }
function primeDivisors(n) {
  const out=[];
  for (let k=2; k<=n; ++k) if(n%k===0) {
    out.push(k);
    while(n%k===0) n/=k;
  }
  return out;
}
function checkModules(n,r,s) {
  const N=n**r, digits=Array.from({length:N},(_,v)=>
    Array.from({length:r},(_,i)=>Math.floor(v/n**i)%n));
  function linear(a,b,c) {
    return digits[a].reduce((v,x,i)=>v+((x+c*digits[b][i])%n)*n**i,0);
  }
  let counts=new Map([["0",1n]]);
  const nextCache=new Map();
  for(let j=0;j<s;++j) {
    const next=new Map();
    for(const [id,weight] of counts) {
      if(!nextCache.has(id)) {
        const M=id.split(",").map(Number), images=[];
        for(let x=0;x<N;++x) {
          const H=new Set();
          for(const b of M) for(let t=0;t<n;++t) H.add(linear(b,x,t));
          images.push(key(H));
        }
        nextCache.set(id,images);
      }
      for(const image of nextCache.get(id)) next.set(image,(next.get(image)||0n)+weight);
    }
    counts=next;
  }
  let tuples=0n, weighted=0n, squaredFamilies=0;
  const common=Math.sqrt(n);
  const checkSquared=Number.isInteger(common) && common>1;
  const commonMultiples=checkSquared?Array.from({length:N},(_,x)=>linear(0,x,common)):[];
  for(const [id,c] of counts) {
    const M=id.split(",").map(Number);
    const members=new Set(M);
    const selected=checkSquared && commonMultiples.every(x=>members.has(x));
    if(selected) ++squaredFamilies;
    let num=BigInt(M.length)**BigInt(s), den=1n;
    for(const p of primeDivisors(n)) {
      const pM=new Set(M.map(x=>linear(0,x,p)));
      let residues=M.length/pM.size,t=0;
      while(residues>1) { residues/=p; ++t; }
      if(residues!==1||t>r) throw Error("invalid generator rank");
      if(selected && t!==r) throw Error("squared-modulus rank failure");
      for(let i=0;i<t;++i) {
        const z=BigInt(p)**BigInt(s);
        num*=z-BigInt(p)**BigInt(i); den*=z;
      }
    }
    if(c*den!==num) throw Error("wrong fiber cardinality");
    tuples+=c;
    weighted+=BigInt(M.length)**BigInt(s);
  }
  const total=BigInt(N)**BigInt(s);
  if(tuples!==total) throw Error("partition failure");
  const g=gcd(weighted,total);
  return [n,r,s,counts.size,tuples.toString(),weighted/g+"/"+total/g,checkSquared?squaredFamilies:"-"].join("  ");
}
const moduleCases=[[4,2,3],[9,2,3],[6,2,3],[8,2,3],[12,2,3],[4,3,4],[2,3,4],[3,3,4]];
console.log("n  r  s  spans  tuples  sum(index^-s)  squared-family tested");
for(const c of moduleCases) console.log(checkModules(...c));

// Twice the homogeneous coefficient of t^2, with exact integral entries.
let seed=18731;
function rand() { seed=(1664525*seed+1013904223)>>>0; return seed%7-3; }
function matrix(n, f) { return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j))); }
function add(a,b) { return matrix(a.length,(i,j)=>a[i][j]+b[i][j]); }
function mul(a,b) { return matrix(a.length,(i,j)=>a[i].reduce((t,x,k)=>t+x*b[k][j],0)); }
function term2(a) {
  let out=matrix(a[0].length,()=>0);
  for(let i=0;i<a.length;++i) for(let j=i;j<a.length;++j) {
    const m=mul(a[i],a[j]); out=add(out,i===j?m:add(m,m));
  }
  return out;
}
for(let trial=0;trial<400;++trial) {
  const n=1+(trial%5),rank=Math.floor(trial/5)%(n+1);
  const A=[0,1,2].map(()=>matrix(n,()=>rand()));
  const proj=matrix(n,(i,j)=>+(i===j && i<rank));
  const rest=matrix(n,(i,j)=>+(i===j && i>=rank));
  const corner=x=>mul(mul(proj,x),proj);
  const all=corner(term2(A)), cuts=term2(A.map(corner));
  let crosses=matrix(n,()=>0);
  for(let i=0;i<3;++i) for(let j=i;j<3;++j) {
    const cross=corner(mul(mul(A[i],rest),A[j]));
    crosses=add(crosses,i===j?cross:add(cross,cross));
  }
  if(JSON.stringify(all)!==JSON.stringify(add(cuts,crosses))) throw Error("quadratic coefficient");
}
function fact(n) { let z=1n; for(let j=2n;j<=BigInt(n);++j) z*=j; return z; }
let checked=0;
for(let k=2;k<=21;++k) for(let i=0;i<3;++i) for(let j=0;j<3;++j) {
  let total=0n;
  for(let a=0;a<=k;++a) for(let b=0;b<=k-a;++b) {
    const m=[a,b,k-a-b];
    const pairs=i>j?0:i===j?m[i]*(m[i]-1)/2:m[i]*m[j];
    total+=(fact(k)/(fact(a)*fact(b)*fact(k-a-b)))*BigInt(pairs);
  }
  const twice=(i>j?0n:i===j?1n:2n)*BigInt(k*(k-1))*3n**BigInt(k-2);
  if(2n*total!==twice) throw Error("marked pairs");
  checked++;
}
if(21n*15838n+6561n>=22n*15838n) throw Error("tail constant");
console.log("400 exact matrix coefficients; "+checked+" marked-pair identities; rational bound < 22.");