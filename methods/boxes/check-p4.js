// All numerical comparisons below use integers. No dependencies.
// Run with node check-p4.js or substitute another JavaScript print function.
// The program checks finite constants, not the analytic reduction.
"use strict";
const A = [18578,18137,17705,17283,16871,16468,16075,15689,15313,14944,14584,14231,13886,13548,13217,12893,12576,12266,11961,11663,11371,11085,10805,10530,10260,9996,9737,9483,9234,8989,8749,8514,8283,8056,7834,7615,7401,7190,6984,6781,6581,6385,6193,6004,5818,5635,5456,5280,5106,4936,4768,4604,4442,4282,4125,3971,3820,3670,3524,3379,3237,3097,2959,2824,2690,2563,2443,2327,2217,2111,2010,1914,1822,1733,1649,1569,1492,1419,1349,1282,1218,1157,1099,1043,990,939,891,845,801,759,720,682,645,611,578,547,517,489,462,436,412,389,367,346,326,308,290,273,257,241,227,213,200,188,177,166,155,145,136,127,119,111,104,97,90,84,78,73,68,63,58,54,50,46,42,39,36,33,30,27,25,22,20,18,16,14,12,11,9,8,6,5,4,3,1,0,0,0,0,0];
const B = [9463,9115,8779,8454,8140,7837,7544,7261,6988,6724,6469,6223,5985,5755,5533,5319,5111,4911,4718,4532,4351,4177,4009,3847,3691,3540,3394,3253,3117,2986,2860,2738,2621,2507,2398,2293,2191,2093,1999,1909,1821,1737,1657,1579,1504,1432,1363,1297,1233,1172,1114,1058,1004,952,903,856,811,768,726,687,650,614,580,548,518,489,461,435,411,387,365,344,325,306,288,271,255,240,226,212,199,187,176,165,155,145,136,127,119,111,104,97,90,84,79,73,68,63,58,54,50,46,42,39,36,33,30,27,25,22,20,18,16,14,12,11,9,8,6,5,4,3,1,0,0,0,0,0];
const cap = 9981;
const check = (condition, name) => { if (!condition) throw Error(name) };
check(A.length === 160 && B.length === 128, "lengths");
check(cap >= B[0] && 100*cap + 16*123 >= 1000000, "lower cap");
for (const rows of [A,B]) check(rows.every((x,i)=>x>=0 && (!i || x<=rows[i-1])), "order");

// A and B start at indices 128 and 160. The constant region to the
// left of 160 for B is represented by an extra jump of size 518.
const u = [...A,0];
const v = [...Array(32).fill(cap),...B,0];
function op(a, i) {
  // Integer scale common to both sides is 10^6 * 10^4 * 1000 * i^2.
  const s = BigInt(i)**2n;
  let total=124n*16n*10000n*(1001n*122n*32n**2n-1000n*s);
  for (let j=128; j<288; j++) {
    if (i>=j+33) continue;
    const diff=BigInt(a[j-128]-a[j-127]);
    total+=1000000n*diff*(1001n*BigInt(j+33)**2n-1000n*s);
  }
  return total;
}
function bound(a,i) {
  return 1000n*BigInt(i)**2n*(1000000n*BigInt(a[i-128])+123n*16n*10000n);
}
for(let i=128;i<288;i++) {
  check(op(v,i)<=bound(u,i),"A "+i);
  if(i>=160) check(op(u,i)<=bound(v,i),"B "+i);
}
for(let k=0;k<16;k++) {
  const i=288+2*k, m=BigInt(k+1);
  const poly=24576n+48n*m*m-1536n*m-m*m*m;
  const rhs=poly*1000n*BigInt(i)**2n*123n*16n*10000n;
  for(const row of [u,v]) check(24576n*op(row,i)<=rhs,"tail "+i);
}
const U=1000000n+100n*BigInt(A[191-128])+16n*124n;
const L=1000000n-100n*BigInt(B[191-160])-16n*124n;
check(U===1284384n && L===724216n,"s > 191/32");

// D[k,t] majorizes the sum of 1/(k! * product a_i) over all ordered
// tuples of integers a_i >= 30 with sum <= t. Scale is 10^10.
const scale=10n**10n;
let d=Array(331).fill(scale), total=0n;
const masses=[];
for(let k=1;k<=10;k++) {
  const next=Array(331).fill(0n);
  for(let i=30*k;i<=330;i++) {
    const n=BigInt(i);
    next[i]=next[i-1]+(d[i-30]+n-1n)/n;
  }
  d=next;
  if(k>=4) {masses.push(d[330]);total+=d[330]}
}
check(total*1000n<269n*scale,"mass");

// eta=1/1000, R=1+eta. Since log R >= eta/R,
// (eta/log R)^(j-1) <= R^10, and 2R-R^(-j) <= 1+13eta for j<=11.
check(1001n**10n*1013n<1000n**10n*1024n,"boxes");
check(2n*U*1024n*269n<708000n*1000n*1000n,"total loss");
check(708000n<L,"strict surplus");
console.log("All finite checks passed.",{U,L,masses,total});
