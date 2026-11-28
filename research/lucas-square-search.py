"""A finite check of Robert Israel's OEIS A362528, https://oeis.org/A362528.

Does any N have four representations N = L_i + x², with i,x ≥ 0?
This file checks every N < L_101 by enumerating pairs of representations.
Run with Python 3 and SymPy: python lucas-square-search.py

For A < B chosen from the Lucas numbers, x² + A = y² + B forces
(x-y)(x+y) = B-A. Every valid pair thus occurs among the divisor pairs
u,v of B-A with u ≤ v and equal parity. Each gives y = (v-u)/2.
A number with r representations appears exactly r*(r-1)/2 times.
"""
from collections import Counter
from functools import cache
from itertools import combinations, count
from math import gcd, isqrt, prod
from sympy import factorint

@cache
def factor(n):
    factors = {int(p): int(e) for p, e in factorint(n).items()}
    assert prod(p**e for p, e in factors.items()) == n
    assert all(e > 0 and certify_prime(p) for p, e in factors.items())
    return factors

@cache
def certify_prime(p):
    if p == 2:
        return True
    if p < 3 or p % 2 == 0:
        return False
    # Full factorization of p-1 and Pocklington's criterion certify primality.
    # Separate witnesses for its distinct prime divisors suffice.
    for q in factor(p-1):
        for a in count(2):
            if a >= p:
                return False
            if pow(a, p-1, p) == 1 and gcd(pow(a, (p-1)//q, p)-1, p) == 1:
                break
    return True

def divisors(n):
    values = [1]
    for p, e in factor(n).items():
        values = [d * p**j for d in values for j in range(e + 1)]
    return values

def check(last_index):
    lucas = [2, 1]
    while len(lucas) <= last_index + 1:
        lucas.append(lucas[-2] + lucas[-1])
    limit = lucas.pop() - 1
    pair_counts = Counter()
    for a, b in combinations(sorted(lucas), 2):
        delta = b - a
        if delta % 4 == 2:
            continue
        for u in divisors(delta):
            v = delta // u
            if u > v or (v-u) % 2:
                continue
            n = b + ((v-u)//2)**2
            if n <= limit:
                pair_counts[n] += 1

    triples = sorted(n for n, pairs in pair_counts.items() if pairs >= 3)
    quadruples = []
    for n in triples:
        hits = [(i, isqrt(n-a)) for i, a in enumerate(lucas)
                if n >= a and isqrt(n-a)**2 == n-a]
        assert len(hits)*(len(hits)-1)//2 == pair_counts[n]
        if len(hits) >= 4:
            quadruples.append((n, hits))
    print(f"Checked 0 through {limit} inclusive.")
    print(f"{len(triples)} numbers have at least three representations.")
    print("First number with exactly three:", triples[0])
    print("Numbers with at least four:", quadruples)

if __name__ == "__main__":
    check(100)
