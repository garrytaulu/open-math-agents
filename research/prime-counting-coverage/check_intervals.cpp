// Check Sun's A239884 on a finite interval. Requires primesieve 12.12.
// With its include and library paths configured:
// c++ -O3 -std=c++17 check_intervals.cpp -lprimesieve -pthread -o check_intervals
// ./check_intervals 1 300000 [witnesses.tsv]
#include <primesieve.hpp>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;

struct PrimeStream {
    primesieve::iterator it;
    U index = 0, value = 0;
    U at(U target) {
        if (target < index) throw std::logic_error("prime indices out of order");
        while (index < target) { value = it.next_prime(); ++index; }
        return value;
    }
};

int main(int argc, char** argv) {
    if (argc != 3 && argc != 4) return 2;
    const U low = std::stoull(argv[1]), high = std::stoull(argv[2]);
    if (low == 0 || high < low || high > 10000000) return 2;
    const U count = high - low + 1;
    std::vector<U> todo(count), witness(count), root(count);
    std::iota(todo.begin(), todo.end(), low);
    PrimeStream inner, outer;
    U lastRoot = 0, lastRight = 0, maxK = 0, hardest = 0;
    for (U s = 0; !todo.empty(); ++s) {
        const U left = s == 0 ? 0 : outer.at(inner.at(s * s));
        if (left > high * high) break;
        const U right = outer.at(inner.at(s * s + 1));
        std::size_t remaining = 0;
        for (U n : todo) {
            const U k = (left == 0 ? 1 : (left-1)/n+1);
            if (k <= n && k*n < right) {
                witness[n-low] = k;
                root[n-low] = s;
                if (k > maxK) { maxK = k; hardest = n; }
            } else {
                todo[remaining++] = n;
            }
        }
        todo.resize(remaining);
        lastRoot = s;
        lastRight = right;
        if (s % 1000 == 0)
            std::cerr << "square root " << s << ", unresolved " << remaining << '\n';
    }
    if (argc == 4) {
        std::ofstream table(argv[3]);
        for (U n = low; n <= high; ++n)
            table << n << '\t' << witness[n-low] << '\t' << root[n-low] << '\n';
        if (!table) return 2;
    }
    std::cout << "range " << low << ".." << high << ", verified " << (count-todo.size())
              << ", unresolved " << todo.size() << ", largest least multiplier " << maxK
              << " at n=" << hardest << ", last square root " << lastRoot
              << ", last exclusive endpoint " << lastRight << '\n';
    return todo.empty() ? 0 : 1;
}
