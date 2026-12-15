// Integer certificate for the numerical part of the (P3,P5) estimate.
// Run with node check-p35.js. Each ratio of integers rounded upwards
// uses ceil. Math.min below is applied only to small integer indices.
// The analytic claims behind the inequalities are described in p35.md.
"use strict";
const K=10n**12n,E=3173n*K/1000n;
function ceil(a,b){return (a+b-1n)/b}
function logUpper(A,B){
  let v=ceil((A-B)*K,A+B),p=v,s=0n;
  if(v>K/2n)throw Error("log range");
  for(let i=1n;i<49n;i+=2n){s+=ceil(2n*p,i);p=ceil(p*v*v,K*K)}
  return s+ceil(8n*p,147n)
}
// Upper bound for 2 * A^2 * log(A/C) - 3 A^2 + 4 A C - C^2, scaled by K.
function J(A,C){return A<=C?0n:2n*A*A*logUpper(A,C) - (3n*A*A-4n*A*C+C*C)*K}
function sel(A,B,T,U){
  const H=2n*A*A*K-J(A,T)-J(A,U);
  if(H<=0n) throw Error("Selberg bound");
  return ceil(4n*B*B*K*E,H)
}
function iteration(h,max,cycles){
 const n=h*max,tail=K/200000n;
 let l=Array(n+1).fill(K),u=Array(n+1).fill(99n*K);
 for(let i=3*h;i<n;i++){
   const a=BigInt(Math.min(i,11*h/2)),b=BigInt(2*h);
   const q=sel(a,b,b,b)-K;
   u[i]=q<u[i-1]?q:u[i-1];
 }
 l[n]=u[n]=tail;
 for(let t=0;t<cycles;t++){
   let L=BigInt(n*n)*tail,U=L;
   const l1=l.slice(),u1=u.slice();
   for(let i=n-1;i>=4*h;i--){
     let x=BigInt(i*i),w=BigInt(2*i+1);
     L+=w*u[i-h];U+=w*l[i-h];
     const ln=ceil(L,x),un=ceil(U,x);
     if(ln<l[i])l1[i]=ln;
     if(un<u[i])u1[i]=un;
   }
   l=l1;u=u1;
 }
 return K-l[6*h-1]
}
function roughDP(m,U,j0){
 const n=U-m;
 let p=Array(n+1).fill(K),s=0n;
 for(let j=1;(j+1)*m<=U;j++){
  let q=Array(n+1).fill(0n);
  for(let i=m*j;i<=n;i++)q[i]=q[i-1]+ceil(p[i-m],BigInt(i))
  if(j+1>=j0)s+=q[n];
  p=q
 }
 return s
}
function layer(h){
  let s=0n;
  for(let i=h;i<7*h/5;i++){
     // x in [i/h,(i+1)/h]. Lower level uses right edge, filter ends at left edge.
     let b=BigInt(2*h),a=BigInt(6*h-i-1);
     s+=ceil(sel(a,b,b,BigInt(2*i)),BigInt(i))
  }
  return s
}
function check(e,s){if(!e)throw Error(s)}
function constants(){
  // H_128 - 7 log(2) - 1/258 is an upper bound for Euler's constant.
  let H=0n,L=0n;
  for(let i=1n;i<=128n;i++)H+=ceil(K,i);
  for(let j=1n;j<25n;j+=2n)L+=2n*K/(j*3n**j);
  const q=2n*(H-7n*L-K/258n);
  check(q>0n&&q<2n*K,"range");
  let t=K,total=K;
  for(let j=1n;j<=18n;j++){t=ceil(t*q,j*K);total+=t}
  check(total+t<E,"exp(2 gamma)");
  // e^15 >= sum_{j<=27} 15^j/j! > 16*200000.
  t=K;total=K;
  for(let j=1n;j<=27n;j++){t=t*15n/j;total+=t}
  check(total>16n*200000n*K,"tail at 15");
}
constants();
const F=iteration(128,15,64);
const B=layer(1000);
const Q=roughDP(350,3000,4);
const R=roughDP(350,4200,6);
const S=sel(3n,1n,1n,3n);
const T=sel(15n,5n,7n,15n);
const surplus=F-B-ceil(Q*S,K)-ceil(R*T,K);
check(F>=8786n*K/10000n,"base");
check(B<=4617n*K/10000n,"roughness change");
check(Q<=4271n*K/10000n,"rough left");
check(R<=301n*K/10000n,"rough right");
check(S<=8923n*K/10000n,"sieve on left");
check(T<=7720n*K/10000n,"sieve on right");
check(surplus>=127n*K/10000n,"surplus");
console.log("Scale and bounds",K,F,B,Q,R,S,T,surplus);
