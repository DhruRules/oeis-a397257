"""Prove the fixed-point classification using distinct floor quotients. Python 3.9+."""

from collections import Counter
from itertools import accumulate
from math import isqrt


def digit_product(n):
    product = 1
    while n:
        n, digit = divmod(n, 10)
        product *= digit
    return product


# The empty decimal string has product 1 in the prefix recursion.
small_products = [1]
for n in range(1, 1_000_000):
    small_products.append(small_products[n // 10] * (n % 10))


def product(n):
    return small_products[n] if n < len(small_products) else digit_product(n)


def check_square_root_bound():
    digit_sum = 0
    for x in range(1, 316230):
        digit_sum += small_products[x]
        if x >= 31622 and 45 * (1 + digit_sum) > x * x:
            raise ArithmeticError(f"Digit sum exceeded its bound at {x}")


def suffix_bounds(width, short_indices=100):
    size = 10**width
    padded = [product(j) if j >= size // 10 else 0 for j in range(size)]
    # For width zero there is one empty suffix, with product 1.
    ranked_sums = list(accumulate(sorted(padded, reverse=True), initial=0))
    # For m <= short_indices, record the maximum in each possible suffix range.
    rows = [None]
    for m in range(1, short_indices + 1):
        rows.append([
            max(padded[size*r//m : (size*(r+1)-1)//m + 1])
            for r in range(m)
        ])
    return size, ranked_sums, rows, sum(45**i for i in range(1, width + 1))


tables = [suffix_bounds(k) for k in range(6)]
visited = Counter()
resolved = Counter()
fixed = []
excess = []
direct_checks = 0


def check_divisors(n):
    global direct_checks
    direct_checks += 1
    total = 0
    for m in range(1, isqrt(n) + 1):
        if n % m == 0:
            d = n // m
            total += product(m)
            if d != m:
                total += product(d)
    if total == n:
        fixed.append(n)
    if total > n:
        excess.append((n, total))


def check_interval(t, k):
    visited[k] += 1
    size, ranked_sums, rows, bound = tables[k]
    low = t * size
    m = 1
    while m <= t and bound < low:
        q = t // m
        end = t // q
        count = end - m + 1
        suffix_sum = ranked_sums[min(count, size)]
        # A singleton group permits a sharper bound from its one index.
        if count == 1 and m < len(rows):
            suffix_sum = rows[m][t % m]
        bound += product(q) * suffix_sum
        m = end + 1
    if bound < low:
        resolved[k] += 1
    elif k:
        for digit in range(10):
            check_interval(10*t + digit, k - 1)
    elif t < 10**9:
        check_divisors(t)
    else:
        raise ArithmeticError(f"Induction base not certified at {t}")


if __name__ == "__main__":
    check_square_root_bound()
    for n in range(1, 100_000):
        check_divisors(n)
    for prefix in range(1, 100_000):
        check_interval(prefix, 5)
    if fixed != [1, 14, 27, 156, 196]:
        raise ArithmeticError(f"Unexpected fixed points: {fixed}")
    if len(excess) != 34 or max(excess) != (798, 933):
        raise ArithmeticError(f"Unexpected strict excesses: {excess}")
    print("For each suffix width: intervals visited, intervals certified")
    for k in range(5, -1, -1):
        print(k, visited[k], resolved[k])
    print("Direct divisor checks:", direct_checks)
    print("Fixed points:", fixed)
    print("Strict excesses:", len(excess), "last (n, F(n)):", max(excess))
    print("Both induction bases passed.")
