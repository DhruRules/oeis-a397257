# The fixed points of OEIS A397257

For a positive integer $n$, write $P(n)$ for the product of its decimal digits and $F(n)=\sum_{d\mid n} P(d)$. The following computer-assisted proof gives

$$
F(n)=n \quad\Longleftrightarrow\quad n\in\{1,14,27,156,196\}.
$$

The finite computations use the accompanying standalone Node.js program [verify.js](verify.js). The program carries out the bounds using scaled integers with directed rounding. All exponent comparisons use integer powers.

## Retaining the last three digits

Let $a=21/22$, $b=1/22$, and $T=10^7$. The digit inequalities $j^{22}\le(j+1)^{21}$ imply $P(m)\le(m+1)^a$ by induction on decimal length. Indeed, for $m=10q+j$ with $q\ge1$, the induction hypothesis gives the bound $((q+1)(j+1))^a$, and $(q+1)(j+1)\le10q+j+1$.

Let $h(s)$ be the product of the three decimal digits of $s$ padded on the left with zeros, and put $g(s)=h(s)/729$. For $d=1000q+s$, $q\ge1$, we have

$$
P(d)\le h(s)(q+1)^a
 \le g(s)d^a+h(s)(1-s/1000).
$$

The second inequality follows from $1000^a\ge729$ and the bound $a x^{a-1}\le1$ for $x\ge1$. Checking $0\le s<1000$ gives $h(s)(1-s/1000)\le163$. The sum of $P(d)$ over all $1\le d<1000$ equals $45+45^2+45^3=93195$. Thus

$$
\frac{F(n)}{n}
\le n^{-b}\sum_{k\mid n} k^{-a}g((n/k)\bmod 1000)
  +\frac{163\tau(n)+93195}{n}.
$$

We have $\tau(n)\le4 n^{1/3}$. For prime powers, the maximum of $(j+1)^3/p^j$ over $j\ge0$ occurs at $j=3,2,1,1$ for $p=2,3,5,7$, respectively. This follows by taking the ratio of successive terms. The product of the four maxima is at most $4^3$. For $p\ge11$, use $j+1\le 2^j\le p^{j/3}$. Since $215^3\le T$, the error term above is at most $2343/100000$ throughout $n\ge T$.

## Bounds for the divisors

For the small primes $p=2,3,5,7,11,13,17,19,23,29,31$, truncate their exponents in $n$ at

$$
(8,5,4,3,2,2,1,1,1,1,1).
$$

Denote the caps by $c_p$, the truncated exponents by $e_p$, and $A=\prod_p p^{e_p}$. There are 311040 vectors to test. Write any divisor $k$ as $u v$ with $u$ supported on these eleven primes and $v$ coprime to them.

First take $u\mid A$. For each such $v$, put $t=n/(Av)$. All the corresponding residue contributions have sum

$$
H(t)=\sum_{u\mid A} u^{-a}g((At/u)\bmod 1000).
$$

This only depends on $t\bmod 1000$. When $e_2<c_2$, $t$ must be odd. When $e_5<c_5$, $5\nmid t$. Maximize $H$ over these residue classes. The vector of 1000 values can be computed one prime at a time. If $H_0$ refers to the earlier primes, appending a prime $p$ with exponent $i$ gives $H_i(t)=H_0(p^i t)+p^{-a}H_{i-1}(t)$ for $i\ge1$.

For $u\nmid A$, use $g\le1$. Denote by $D$ an upper bound on the sum of $u^{-a}$ over such $u$. The program maintains the mass $B$ of the terms inside the caps and the excess $D$, starting at $B=1,D=0$. For a new prime let $w=p^{-a}$, $L=1+w+\cdots+w^{e_p}$, and set $J=w^{e_p+1}/(1-w)$ when $e_p=c_p$, and $J=0$ otherwise. The updates are $B'=BL$ and $D'=D(L+J)+BJ$. When the cap is reached, $L+J=1/(1-w)$.

It remains to bound the sum of $v^{-a}$ and the outside factor $n^{-b}$. If $n$ has $s$ distinct primes above 31, let $q_1,\ldots,q_s$ be the first $s$ primes starting at 37. Then the main term is at most

$$
(\max_t H(t)+D)
\frac{\prod_{j=1}^s(1-q_j^{-a})^{-1}}
{\max(T,A\prod_{j=1}^s q_j)^b}.
$$

Each actual outside prime is at least its corresponding $q_j$, in increasing order. The numerator thus majorizes the outside geometric series, and the denominator minorizes $n^b$. For all $q\ge37$, $(1-q^{-a})^{-1}<11/10<q^b$, which follows at 37 by integer powers and then by monotonicity. Consequently the displayed ratio decreases after $A\prod q_j\ge T$. The verifier checks all $s$ through the first crossing. In the implementation, $A$ can be replaced with $\min(A,10^{12})$ everywhere it is used as a lower bound on magnitude.

## Exact computation

The program rounds numerator weights up at scale $10^5$ and rounds lower bounds for the denominator down. The upper weight for $p^{-a}$ is the least integer $w$ with $w^{22}p^{21}\ge(10^5)^{22}$, divided by $10^5$. A table of integer magnitude bounds spaced by approximately 1% bounds $x^b$ from below. Each denominator uses the greatest table magnitude at most $x$, followed by a lower integer-power bound on its $22$nd root. All positive-integer divisions used for the scaled rounding have checked numerators below $2^{52}$. Power comparisons use arbitrary-precision integers.

The maximum upper bound on the main term is $93285/100000$. The combined bound gives $F(n)/n\le95628/100000<1$ for every $n\ge10^7$.

For $1\le n<10^7$, a divisor sieve adds $P(d)$ to every positive multiple of $d$ in the interval. Each sum fits in an unsigned 32-bit integer because $P(d)\le d$ and $\sigma(n)\le n(1+\log n)$. This gives exactly $1,14,27,156,196$ as fixed points. Exactly 34 inputs satisfy $F(n)>n$, the largest being $798$ with $F(798)=933$. It follows that $F(n)<n$ for every $n\ge799$.
