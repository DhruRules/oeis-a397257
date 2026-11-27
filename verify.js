"use strict";

// Independent exact certificate. Run "node verify.js" using Node.js 18+.
const assert = require("node:assert/strict");
const threshold = 10_000_000;
const magnitudeCap = 1_000_000_000_000;
const modulus = 1000;
const scale = 100_000;
const primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59];
const caps = [8, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1];
// Products and quotients used in the inner loops have < 2^53 integer
// numerators. Integer division of a numerator <= 2^52 by a positive
// integer yields the correct floor under binary64 (the gap to an integer
// is >= 1/denominator and the rounding error is less than half that).
function ceilDiv(a, b) {
  if (!Number.isSafeInteger(a) || !Number.isSafeInteger(b) ||
      a < 0 || b < 1 || a + b > 2 ** 52) throw Error("integer bound");
  return Math.floor((a + b - 1) / b);
}
const mulUp = (a, b) => ceilDiv(a * b, scale);
const divUp = (a, b) => ceilDiv(a * scale, b);
function firstTrue(lo, hi, pred) {
  while (lo < hi) {
    const mid = Math.floor((lo + hi) / 2);
    if (pred(mid)) hi = mid; else lo = mid + 1;
  }
  return lo;
}
const power22 = BigInt(scale) ** 22n;
const weights = primes.map(p => firstTrue(0, scale, t =>
  BigInt(t) ** 22n * BigInt(p) ** 21n >= power22));
const euler = weights.map(w => divUp(scale, scale - w));
assert(11n ** 22n < 37n * 10n ** 22n);
assert(11 * weights[caps.length] < scale);
for (let j = 1n; j <= 9n; j++) assert(j ** 22n <= (j + 1n) ** 21n);

function digitProduct(n) {
  let product = 1;
  while (n > 0) {
    product *= n % 10;
    n = Math.floor(n / 10);
  }
  return product;
}
const suffix = new Int32Array(modulus);
let maxCorrection = 0, shortSum = 0;
for (let s = 0; s < modulus; s++) {
  const h = s < 100 ? 0 : digitProduct(s);
  suffix[s] = ceilDiv(scale * h, 729);
  maxCorrection = Math.max(maxCorrection, ceilDiv(h * (modulus - s), modulus));
  if (s > 0) shortSum += digitProduct(s);
}
// tau(n) <= 4*n^(1/3). Maxima of (e+1)^3 / p^e for p=2,3,5,7:
// after the listed exponent, the next quotient is ((e+2)/(e+1))^3 / p <= 1.
const smallMaxima = [[2, 3], [3, 2], [5, 1], [7, 1]];
let tauNumerator = 1, tauDenominator = 1;
for (const [p, e] of smallMaxima) {
  for (let j = 0; j <= e; j++)
    assert((j + 1) ** 3 * p ** e <= (e + 1) ** 3 * p ** j);
  assert((e + 2) ** 3 <= p * (e + 1) ** 3);
  tauNumerator *= (e + 1) ** 3;
  tauDenominator *= p ** e;
}
assert(tauNumerator <= 64 * tauDenominator);
const cubeFloor = firstTrue(0, 1000, j => j ** 3 > threshold) - 1;
const errorRatio = ceilDiv(scale * 4 * maxCorrection, cubeFloor ** 2)
                   + ceilDiv(scale * shortSum, threshold);

// tabulate lower enclosures of x^(1/22) with a 1% mesh on magnitudes.
const bins = [];
for (let n = threshold; n <= magnitudeCap; n += Math.ceil(n / 100)) {
  const target = BigInt(n) * power22;
  const lo = firstTrue(scale, 4 * scale, k => BigInt(k) ** 22n > target) - 1;
  bins.push([n, lo]);
}
function denominator(n) {
  const index = firstTrue(0, bins.length, k => bins[k][0] > n) - 1;
  return bins[index][1];
}
let worst = 0, patterns = 0, extreme = [];
const current = [];
function visit(depth, values, head, tail, magnitude) {
  if (depth === caps.length) {
    patterns++;
    let maxValue = 0;
    for (let t = 0; t < modulus; t++) {
      if ((current[0] < caps[0] && t % 2 === 0) ||
          (current[2] < caps[2] && t % 5 === 0)) continue;
      maxValue = Math.max(maxValue, values[t]);
    }
    let extra = scale;
    for (let i = caps.length; ; i++) {
      const bound = divUp(mulUp(maxValue + tail, extra),
                          denominator(Math.max(threshold, magnitude)));
      if (bound > worst) {
        worst = bound;
        extreme = [...current, i - caps.length];
      }
      if (magnitude >= threshold) break;
      assert(i < primes.length);
      magnitude *= primes[i];
      extra = mulUp(extra, euler[i]);
    }
    return;
  }
  const p = primes[depth], cap = caps[depth], w = weights[depth];
  let partial = scale, wpow = scale, shift = 1;
  let old = values, mp = magnitude;
  for (let e = 0; e <= cap; e++) {
    current[depth] = e;
    const high = e === cap ? mulUp(mulUp(wpow, w), euler[depth]) : 0;
    const nextTail = mulUp(tail, high ? euler[depth] : partial) + mulUp(head, high);
    visit(depth + 1, old, mulUp(head, partial), nextTail, mp);
    if (e === cap) break;
    shift = shift * p % modulus;
    const next = new Int32Array(modulus);
    for (let t = 0, s = 0; t < modulus; t++) {
      const value = values[s] + mulUp(old[t], w);
      next[t] = value;
      if (next[t] !== value) throw Error("array bound");
      s += shift;
      if (s >= modulus) s -= modulus;
    }
    old = next;
    wpow = mulUp(wpow, w);
    partial += wpow;
    mp = Math.min(magnitudeCap, mp * p);
  }
}
visit(0, suffix, scale, 0, 1);
console.log({patterns, coefficientNumerator: worst, errorNumerator: errorRatio,
             denominator: scale, maxCorrection, shortSum, extreme});
assert(worst + errorRatio < scale);

// Ordinary divisor sieve for the small interval. The maximum possible sum
// is bounded by sigma(n) <= n*(1+log n) < 2^32 for n < 10^7.
const sums = new Uint32Array(threshold);
for (let d = 1; d < threshold; d++) {
  const contribution = digitProduct(d);
  if (contribution === 0) continue;
  for (let n = d; n < threshold; n += d) sums[n] += contribution;
}
const fixed = [];
let greaterCount = 0, greatest = 0;
for (let n = 1; n < threshold; n++) {
  if (sums[n] === n) fixed.push(n);
  if (sums[n] > n) {
    greaterCount++;
    greatest = n;
  }
}
console.log({checkedBelow: threshold, fixed, greaterCount, greatest, valueAtGreatest: sums[greatest]});
assert.deepEqual(fixed, [1, 14, 27, 156, 196]);
assert.equal(greaterCount, 34);
assert.equal(greatest, 798);
assert.equal(sums[798], 933);
