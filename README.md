# The five fixed points of the divisor digit-product sum

**Dhruvik Patel, with OpenAI Codex · November 27, 2026.** Computer-assisted research note.

**Theorem.** Let $P(d)$ be the product of the decimal digits of a positive integer $d$, and put $F(n)=\sum_{d\mid n}P(d)$. Then

$$
F(n)=n \quad\Longleftrightarrow\quad n\in\{1,14,27,156,196\}.
$$

In fact, $F(n)<n$ for every $n\ge799$. The cutoff is sharp because $F(798)=933$. These are the fixed-point conjecture of M. F. Hasler and the strict inequality in the companion entry. David Radcliffe previously reported excluding further fixed points through $10^9$ and proved $F(n)/n\to0$. [OEIS A397257](https://oeis.org/A397257/internal) · [OEIS A093811](https://oeis.org/A093811)

## 1. An upper bound that survives appending a digit

Write $Q(n)=\{\lfloor n/m\rfloor:1\le m\le n\}$, taking each distinct value once. Define $H(n)=\sum_{q\in Q(n)}P(q)$ and $S(x)=\sum_{j=1}^xP(j)$ for integer $x\ge0$. Every divisor $d\mid n$ occurs in $Q(n)$ by taking $m=n/d$. Hence $F(n)\le H(n)$.

Take $n=10t+a$ with $0\le a\le9$, and set $x=\lfloor\sqrt t\rfloor$. For $1\le m\le x$, the parents $\lfloor t/m\rfloor$ are distinct, since $m(m+1)<t$ for $m<x$. Writing $t=mq+r$, one has

$$
\left\lfloor\frac{10t+a}{m}\right\rfloor
=10q+\left\lfloor\frac{10r+a}{m}\right\rfloor .
$$

The last term is a single digit. These indices therefore contribute at most $9H(t)$. For $m\ge x+1$, the inequality $10t+a<10(x+1)^2$ bounds each quotient by $10x+9$. Summing distinct values gives

$$
H(10t+a)\le9H(t)+S(10x+9). \tag{1}
$$

Appending each of the digits 0 through 9 after every positive prefix through $x$, and including the one-digit integers, gives $S(10x+9)=45(1+S(x))$.

**Auxiliary bound.** For every $x\ge31622$, $45(1+S(x))\le x^2$. The verifier checks the inequality directly for $31622\le x\le316229$ using integer arithmetic. If it holds at $y\ge31622$, then for any digit $b$,

$$
45(1+S(10y+b))
\le 45+45^2(1+S(y))
\le 45+45y^2
\le (10y+b)^2.
$$

The finite interval includes the ten children of 31622. Every integer above its upper endpoint has a parent at least 31623, so induction proves the auxiliary bound.

For $t\ge10^9$, equation (1) now gives $H(10t+a)\le9H(t)+t$. Thus $H(t)<t$ implies $H(10t+a)<10t+a$, including $a=0$. It suffices to verify **one decade**, $10^9\le t<10^{10}$. Every larger integer has an ancestor in this decade.

## 2. The finite certificate

The program certifies whole intervals of integers with the same decimal prefix. Consider $n=Rt+a$, where $R=10^k$ and $0\le a<R$. Indices $m>t$ produce quotients below $R$, contributing at most

$$
S(R-1)=\sum_{j=1}^{k}45^j .
$$

For $m\le t$, let $q=\lfloor t/m\rfloor$. The new quotient has the form $Rq+s$, $0\le s<R$. Its digit product equals $P(q)$ times the product of the $k$ suffix digits of $s$, including any leading zeros. For $k=0$ the empty suffix has product one.

For a given $q$, the indices $m$ form one consecutive group ending at $\lfloor t/q\rfloor$. If the group has $c$ indices, it can produce at most $\min(c,R)$ distinct suffixes. The sum of the largest $\min(c,R)$ padded suffix products bounds their contribution before multiplication by $P(q)$. For a group consisting of a single $m\le100$, the program uses the sharper maximum over the interval

$$
\left\lfloor Rr/m\right\rfloor
\ \le s\le\
\left\lfloor (R(r+1)-1)/m\right\rfloor,\qquad r=t\bmod m .
$$

Adding these nonnegative bounds gives an upper bound for $H(n)$ throughout the prefix interval. If it is less than $Rt$, the entire interval satisfies $F(n)\le H(n)<n$. Otherwise the program splits the interval by its next decimal digit.

The initial prefixes $1\le t<10^5$, with $k=5$, cover $10^5\le n<10^{10}$. Direct divisor enumeration covers $1\le n<10^5$ and every remaining singleton below $10^9$. Throughout the induction base the verifier requires $H(n)<n$. A single uncertified integer there would halt it.

The prefix search reached 6,560 singletons. Its quotient bound certified 5,875 of them. The remaining 685 all lay below $10^9$. Including the first 99,999 integers, the verifier evaluated $F$ directly at 100,684 inputs. These evaluations identify the five fixed points and exactly 34 inputs with $F(n)>n$, the last at 798. Equation (1) covers every integer beyond the finite range. This proves the theorem.

## Reproducing the result

The Lean project gives the unconditional fixed-point list and the sharp cutoff. Run `lake exe cache get` and `lake build Solution` with the pinned toolchain. The finite verification uses 10,337 adjacent intervals from 799 through 9,999,999,999. For each interval it bounds the contribution of the first few complementary indices directly. For larger indices it groups floor quotients by their decimal prefixes. The same bound for this remaining contribution can serve several adjacent intervals. Lean checks every arithmetic inequality and verifies that the intervals cover both required ranges. [Theorems](Solution.lean) · [Interval bound](IntervalCheck.lean) · [Certificate checker](CheckBands.lean) · [Coverage](Certificate/Coverage.lean)

For the interval bound used by Lean, let $T_K(n)$ denote the sum of $P(q)$ over distinct quotients $q=\lfloor n/m\rfloor$ with $K<m\le n$. A positive parent $q=\lfloor t/m\rfloor$ occurs for $c=\lfloor t/q\rfloor-\lfloor t/(q+1)\rfloor$ possible indices. Its distinct children after appending a digit have total product at most $P(q)\min(45,9c)$. Each additional group of $9P(q)$ beyond the first can occur only when $j q^2\le t$, where $j=1,2,3,4$. The one-digit children together contribute at most 45. With $S$ as above, this gives, for every $0\le r<10$,

$$
T_K(10t+r)\le 9T_K(t)+45+
9\sum_{j=1}^4 S\!\left(\min\!\left(\left\lfloor\frac{t}{K+1}\right\rfloor,
\left\lfloor\sqrt{t/j}\right\rfloor\right)\right).
$$

The interval endpoints and cutoffs are already in the repository. Run `node generate_bands.mjs --write` to regenerate them. The generator selects the partition. Lean verifies coverage and the numerical bounds. [Proof of the tail inequality](QuotientTail.lean) · [Witness generator](generate_bands.mjs) · [Decimal induction](QuotientBounds.lean)

The first proof uses Python 3.9 or later and only the standard library. The second proof uses Node.js 18 or later and its built-in modules. Run each command from the directory containing these files.

~~~sh
python verify_quotients.py
node verify.js
~~~

The Python certificate uses arbitrary-precision integers throughout. It checks the two induction bases and reports all five fixed points, 34 strict excesses and the last pair $(798,933)$. [Python verifier](verify_quotients.py)

The second proof uses the last three decimal digits of each divisor together with the prime factorization of $n$. Its 311,040 cases give $F(n)/n\le95628/100000$ for every $n\ge10^7$. An ordinary divisor sieve independently checks every smaller positive integer. [Prime-factor proof](prime-factors.md) · [Node.js verifier](verify.js)

## A separate exact identity in the entry

The A397257 entry also proposes an exact value for $F(10^k-2)$. For $k\ge2$, put $n=10^k-2$. The decimal forms of $n$ and $n/2$ give $P(n)=8\cdot9^{k-1}$ and $P(n/2)=4\cdot9^{k-1}$. The additional divisors 1 and 2 contribute another 3. Consequently $F(10^k-2)\ge(4/3)9^k+3$, which disproves the exact identity as written. The companion entry formulates an asymptotic question about these values. [A397257, OEIS source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A397/A397257.seq) · [A093811, OEIS source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A093/A093811.seq)

## Contributions and review

M. F. Hasler posed the fixed-point conjecture and the sharp inequality. Jason Earls introduced the divisor digit-product sum in OEIS A093811. Dhruvik Patel selected the problem and directed this investigation. OpenAI Codex developed the arguments, wrote the verifiers, and drafted the note. Both verifiers were run on the reported results. External mathematical review is welcome.

The code is available under the Apache License 2.0. The two mathematical write-ups are licensed under Creative Commons Attribution 4.0 International. [Code license](LICENSE) · [Manuscript license](LICENSE-manuscript.txt)
