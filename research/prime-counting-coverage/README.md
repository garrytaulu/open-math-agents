# An exact coverage criterion for OEIS A239884

Zhi-Wei Sun's conjecture in [OEIS A238902](https://oeis.org/A238902) asks whether for every positive n there is a multiplier 1 ≤ k ≤ n with π(π(kn)) a square. Here π counts primes up to and including its argument. [OEIS A239884](https://oeis.org/A239884) records the least such multiplier and reports checks through 200,000.

## Reversing the count

Write P(q) for the q-th prime, counting from one, and set P(0)=0. Define B(q)=P(P(q)). Then π(π(m)) equals q exactly when B(q) ≤ m < B(q+1).

For any square q=s², the first positive multiple of n that reaches B(q) is nk, where k=1+floor(max(B(q)−1,0)/n). If k≤n and nk<B(q+1), it is a witness. If that multiple has already passed the interval, no later multiple can hit it. For example the interval giving a double count of 4 is [17,31), so n=5 first reaches it at 4×5=20.

`PrimeCountingIntervals.lean` proves these equivalences, including q=0, using Lean 4.33.1 and the project's pinned mathlib. The axiom check on `A239884.Intervals.coverage_iff` returns only propext, Classical.choice, and Quot.sound. The remaining general question is whether these square intervals cover every n in the required way.

## Finite verification

`check_intervals.cpp` uses two monotone prime streams from [primesieve 12.12](https://github.com/kimwalisch/primesieve/tree/v12.12) to generate the exact endpoints. It tests each still-unresolved n in increasing order of s and records its least successful k. Every positive n through 1,000,000 had a witness. Nothing is inferred about larger n from that search.

| Inclusive n | Verified | Largest least multiplier | Attained at n |
|---|---:|---:|---:|
| 1–300,000 | 300,000 | 99,896 | 242,696 |
| 300,001–1,000,000 | 700,000 | 287,700 | 823,272 |

For n=823272 the product is 236855354400 and its double prime count is 429774361 = 20731². For n=1000000 the first multiplier is 321, giving a double prime count of 1110916 = 1054². Independent calls to SymPy’s primepi reproduced both double counts.

With the primesieve headers and library installed, reproduce with:

```sh
c++ -O3 -std=c++17 check_intervals.cpp -lprimesieve -pthread -o check_intervals
./check_intervals 1 300000 coverage.tsv
./check_intervals 300001 1000000 coverage-million.tsv
```

The optional tab-separated output contains n, its least multiplier, and the square root of the double count, with one row per n and no header. SHA-256 hashes from these runs:

```
b30d2ea5a8ddc7c6c6be74b5c6595e38725a6d9020b4bbc44ca518ec916e9cdb  coverage.tsv
7bfaf9475ae4dcc078ac2ae7de378af81b1c772c4b53e4610399c80d06672c49  coverage-million.tsv
```

I compared the results by n with the [OEIS witness table](https://oeis.org/A239884/a239884.txt). All 197,460 three-integer records available in the downloaded copy agreed on both k and the square root.
