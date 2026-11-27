// Generate interval witnesses. The Lean checker recomputes every bound.
import { mkdirSync, writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

const product = new Uint32Array(1_000_001);
const sum = new Float64Array(product.length);
product[0] = 1;
for (let n = 1; n < product.length; n++) {
  product[n] = product[Math.floor(n / 10)] * (n % 10);
  sum[n] = sum[n - 1] + product[n];
}
function p(n) {
  return n < product.length ? product[n] : (n % 10) * p(Math.floor(n / 10));
}
// Saturation affects only upper bounds already larger than any interval endpoint.
const limit = 10 ** 10;
function s(n) {
  if (n < sum.length) return sum[n];
  const q = Math.floor(n / 10), r = n % 10;
  return Math.min(limit, 45 * (1 + s(q - 1)) + r * (r + 1) / 2 * p(q));
}
function digitMax(lo, hi) {
  if (hi < 10) return Math.max(1, hi);
  const a = Math.floor(lo / 10), b = Math.floor(hi / 10);
  return a === b ? p(hi) : Math.max(p(hi), 9 * digitMax(a, b - 1));
}
function tail(hi, k) {
  const naive = s(Math.floor(hi / (k + 1)));
  if (hi <= k * k || hi < 50) return naive;
  const t = Math.floor(hi / 10), cap = Math.floor(t / (k + 1));
  let error = 45;
  for (let j = 1; j <= 4; j++)
    error += 9 * s(Math.min(cap, Math.floor(Math.sqrt(Math.floor(t / j)))));
  return Math.min(naive, 9 * tail(t, k) + error);
}
function cutoff(lo, hi, divisorsOnly, cap) {
  let head = 0, m = 0;
  for (let step = 4; ; step *= 2) {
    const k = Math.min(step, cap);
    while (m < k) {
      m++;
      const low = divisorsOnly ? Math.floor((lo - 1) / m) + 1 : Math.floor(lo / m);
      const high = Math.floor(hi / m);
      if (low <= high) head += digitMax(low, high);
      if (head >= lo) return;
    }
    if (head + tail(hi, k) < lo) return k;
    if (k === cap) return;
  }
}
const bands = [];
for (let digits = 3; digits <= 10; digits++) {
  const start = bands.length;
  function visit(prefix, size) {
    const lo = prefix * size, hi = lo + size - 1;
    if (hi < 799) return;
    if (lo >= 799) {
      const root = Math.floor(Math.sqrt(hi));
      const cap = size === 1 ? root : Math.min(root, Math.max(256, Math.ceil(4 * Math.sqrt(prefix))));
      let k = cutoff(lo, hi, digits < 10, cap);
      if (k === undefined && size === 1 && digits < 10) {
        k = cutoff(lo, hi, true, hi);
      }
      if (k !== undefined) {
        bands.push([lo, hi + 1, k]);
        return;
      }
      if (size === 1) throw new Error("No certificate at " + lo);
    }
    for (let i = 0; i < 10; i++) visit(prefix * 10 + i, size / 10);
  }
  for (let digit = 1; digit <= 9; digit++) visit(digit, 10 ** (digits - 1));
  const batch = bands.slice(start);
  console.log(digits, "digits,", batch.length, "intervals,", batch.reduce((a,b) => a+b[2],0),
    "head terms, largest cutoff", Math.max(...batch.map(b => b[2])));
}
let expected = 799;
for (const [lo, stop] of bands) {
  if (lo !== expected || lo >= stop) throw new Error("Coverage gap at " + expected);
  expected = stop;
}
if (expected !== 10 ** 10) throw new Error("Unexpected endpoint " + expected);

// Adjacent decimal blocks may admit one cheaper proof across their common
// boundary. Choose a low-cost path through the already certified endpoints.
function combine(input) {
  const count = input.length, cost = new Float64Array(count + 1);
  const next = new Uint32Array(count), cut = new Uint32Array(count);
  for (let i = count - 1; i >= 0; i--) {
    const lo = input[i][0], divisorsOnly = lo < 1e9;
    const end = Math.min(count, i + 256);
    cost[i] = Infinity;
    for (let j = i + 1; j <= end;) {
      const hi = input[j - 1][1] - 1;
      if (divisorsOnly && hi >= 1e9) break;
      const candidate = j === i + 1 ? input[i][2] : cutoff(lo, hi, divisorsOnly,
        Math.min(8192, Math.max(32, Math.floor(Math.sqrt(hi)))));
      if (candidate !== undefined) {
        const price = candidate + 100 + cost[j];
        if (price < cost[i]) {cost[i] = price; next[i] = j; cut[i] = candidate;}
      }
      if (candidate === undefined && j > i + 2) break;
      j += j - i < 10 ? 1 : Math.max(1, Math.floor((j - i) / 5));
    }
  }
  const output = [];
  for (let i = 0; i < count; i = next[i]) output.push([input[i][0],input[next[i]-1][1],cut[i]]);
  return output;
}
const merged = combine(bands);
console.log("Merged intervals",merged.length,"head terms",merged.reduce((a,b)=>a+b[2],0));
const witnesses = [], tails = new Map();
for (const [lo,stop,oldCut] of merged) {
  const hi = stop-1, divisorsOnly = lo<1e9;
  let head = 0, position = 0, chosen;
  for (let trial = 1; ; trial += Math.max(1,Math.floor(trial/8))) {
    const k = Math.min(trial,oldCut);
    while (position<k) {
      const m = ++position;
      const a = divisorsOnly ? Math.floor((lo-1)/m)+1 : Math.floor(lo/m), b = Math.floor(hi/m);
      if (a<=b) head += digitMax(a,b);
    }
    if (head+tail(hi,k)<lo) {chosen = k;break;}
    if (k===oldCut) throw new Error("No cutoff at " + lo);
  }
  let top=hi, bound=tail(hi,chosen);
  for (let step=1e10;step>=1;step/=10) {
    const rounded = Math.floor(hi/step)*step+step-1;
    const value = tail(rounded,chosen);
    if (head+value<lo) {top=rounded;bound=value;break;}
  }
  const key = chosen+"-"+top;
  if (!tails.has(key)) tails.set(key,{id:tails.size,top,cut:chosen,bound});
  witnesses.push({lo,stop,tail:tails.get(key)});
}
console.log("Shared tails",tails.size,"head terms",witnesses.reduce((a,w)=>a+w.tail.cut,0));
if (process.argv[2] && process.argv[2] !== "--write") {
  writeFileSync(process.argv[2], JSON.stringify(witnesses) + "\n");
}
if (process.argv[2] === "--write") {
  const dir = fileURLToPath(new URL("./Certificate/",import.meta.url));
  mkdirSync(dir,{recursive:true});
  const write = (name,lines) => writeFileSync(dir+name+".lean",lines.join("\n")+"\n");
  const pad = (n,len=3) => String(n).padStart(len,"0");
  function header(imports, earlier=[]) {
    return ["module","",...imports.map(i=>"public import "+i),...earlier.map(i=>"import "+i),"",
      "/-! Interval witnesses generated by generate_bands.mjs. Every numerical bound is kernel-checked. -/",
      "@[expose] public section","namespace A397257.Certificate",
      "set_option maxHeartbeats 0","set_option maxRecDepth 100000",""];
  }
  const shardSize=120, entries=[...tails.values()], tailModules=[];
  for(let i=0;i<entries.length;i+=shardSize) {
    const index=tailModules.length, name="Tails"+pad(index);
    tailModules.push("Certificate."+name);
    // Cap the number of simultaneous arithmetic-heavy compilers on 16 GiB runners.
    const src=header(["CheckBands"],index>=3 ? [tailModules[index-3]] : []);
    for(const t of entries.slice(i,i+shardSize)) {
      src.push("def tail"+t.id+" : TailWitness := certifyTail "+t.top+" "+t.cut+" "+t.bound+" (by decide +kernel)");
    }
    src.push("","end A397257.Certificate");
    write(name,src);
  }
  const modules=[], major=[[],[]];
  function join(names) {
    if(names.length===1)return names[0];
    const half=Math.floor(names.length/2);
    return "(Good.append "+join(names.slice(0,half))+" "+join(names.slice(half))+")";
  }
  for(const d of [true,false]) {
    const items=witnesses.filter(w=>(w.lo<1e9)===d);
    for(let cursor=0;cursor<items.length;) {
      const start=cursor;
      let work=0;
      do {work+=items[cursor++].tail.cut+15;} while(cursor<items.length && work<48000);
      const section=items.slice(start,cursor), id=pad(modules.length), name="Bands"+id;
      modules.push("Certificate."+name);
      const imports=[...new Set(section.map(w=>tailModules[Math.floor(w.tail.id/shardSize)]))].sort();
      const index=modules.length-1;
      const src=header(imports,index>=2 ? [modules[index-2]] : []), subs=[];
      for(let j=0;j<section.length;) {
        const pos=j;
        let cost=0;
        do {cost+=section[j++].tail.cut+15;} while(j<section.length && cost<1150 && j-pos<48);
        const group=section.slice(pos,j), sub="range"+id+"_"+subs.length;
        subs.push(sub);
        src.push("private theorem "+sub+" : Good "+d+" "+group[0].lo+" "+group.at(-1).stop+" :=",
          "  checkBands_sound _ _ ["+group.map(w=>"("+w.stop+", tail"+w.tail.id+")").join(", ")+"] _ (by decide +kernel)","");
      }
      const field="section"+id;
      src.push("theorem "+field+" : Good "+d+" "+section[0].lo+" "+section.at(-1).stop+" :=",
        "  "+join(subs),"","end A397257.Certificate");
      major[d?0:1].push(field);
      write(name,src);
    }
  }
  const src=header(modules);
  src.push("theorem divisors : Good true 799 1000000000 :=","  "+join(major[0]),"",
    "theorem quotients : Good false 1000000000 10000000000 :=","  "+join(major[1]),"",
    "end A397257.Certificate");
  write("Coverage",src);
  console.log("Wrote",tailModules.length,"tail modules and",modules.length,"interval modules.");
}
