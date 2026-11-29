#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Point = pair<int, int>;
const int dx[] = {1, 1, 0, -1, -1, -1, 0, 1},
          dy[] = {0, 1, 1, 1, 0, -1, -1, -1};
struct Tip {
  int x, y, d;
  bool marked;
};
using Proposal = Tip;

// A doubled-coordinate midpoint identifies a physical stick except for a pair
// of crossing diagonals. Distinguish those by slope in this round's proposals.
struct Growth {
  set<Point> occupied, midpoints;
  vector<Tip> tips;
  void edge(int x, int y, int d) {
    occupied.emplace(x, y);
    occupied.emplace(x + dx[d], y + dy[d]);
    midpoints.emplace(2 * x + dx[d], 2 * y + dy[d]);
  }
  void root(int x, int y, int d) {
    edge(x - dx[d], y - dy[d], d);
    tips.push_back({x, y, d, false});
  }
  void step(int labelFirstDirection = -1) {
    map<Point, pair<int, Proposal>> props;
    for (auto a : tips)
      for (int turn : {1, 7}) {
        int d = (a.d + turn) % 8;
        Point mid = {2 * a.x + dx[d], 2 * a.y + dy[d]};
        if (midpoints.count(mid))
          continue;
        auto &[axes, p] = props[mid];
        axes |= 1 << (d % 4);
        p = {a.x + dx[d], a.y + dy[d], d,
             a.marked || (a.x == 0 && a.y == 0 && d == labelFirstDirection)};
      }
    map<Point, pair<int, Proposal>> arrivals;
    for (auto &[mid, entry] : props) {
      auto [axes, p] = entry;
      if (axes & (axes - 1))
        continue;
      midpoints.insert(mid);
      auto &[count, arrival] = arrivals[{p.x, p.y}];
      ++count;
      arrival = p;
    }
    tips.clear();
    for (auto &[q, entry] : arrivals) {
      auto [count, p] = entry;
      if (occupied.insert(q).second && count == 1)
        tips.push_back({p.x, p.y, p.d, p.marked});
    }
  }
};

struct Check {
  bool axial;
  int period;
  int spacing() const { return axial ? period : period / 2; }
  int gap(const Tip &p, int t) const {
    return axial ? t - p.x : 3 * t / 2 - p.x - p.y;
  }
  int along(const Tip &p) const { return axial ? p.y : p.x; }
  int width() const { return axial ? period / 2 - 1 : period - 2; }
  void verify(const Growth &g, int t, int phase, int cells,
              bool eligibleOnly) const {
    for (auto p : g.tips) {
      int j = along(p);
      if (cells && (j < 0 || j >= cells * spacing()))
        continue;
      if (eligibleOnly && !p.marked)
        continue;
      int z = gap(p, t);
      if (z > width())
        continue;
      if (z != 0 || (!eligibleOnly && (p.d != (axial ? 0 : 1) ||
                                       (j - phase) % spacing() != 0))) {
        cerr << "failure: " << axial << " period " << period << " age " << t
             << " position " << p.x << "," << p.y << " gap " << z << endl;
        exit(1);
      }
    }
  }
  void frontOnly(Growth &g, int t, bool mark) const {
    vector<Tip> front;
    set<int> positions;
    for (auto p : g.tips)
      if (gap(p, t) == 0) {
        positions.insert(along(p));
        front.push_back(p);
      }
    for (auto &p : front) {
      int j = along(p), u = spacing();
      p.marked = mark && positions.count(j - u) && positions.count(j + u);
    }
    g.tips = move(front);
  }
  void tile(const vector<int> &bits, int first, int cells) const {
    int u = spacing();
    Growth g;
    // From a forward root, eight front steps give two sites (Pascal row 4).
    set<Point> initial;
    for (int i = 0; i < (int)bits.size(); ++i)
      if (bits[i]) {
        int j = (first + i) * u;
        for (int a : {0, 4}) {
          Point q =
              axial ? Point{8, j - 4 + 2 * a} : Point{j + 4 + a, -j + 8 - a};
          if (!initial.insert(q).second)
            initial.erase(q);
        }
      }
    for (auto [x, y] : initial)
      g.root(x, y, axial ? 0 : 1);
    for (int t = 8; t < 2 * period;) {
      if (t == period || (t > 8 && t < period && (t & (t - 1)) == 0))
        frontOnly(g, t, t == period);
      g.step();
      ++t;
      if (t == 2 * period - 3)
        verify(g, t, 0, cells, true);
    }
    verify(g, 2 * period, 0, cells, false);
  }
  // At the actual chamber start use its own zigzag or staircase, including
  // spurs.
  Growth chamber(int s) const {
    Growth g;
    if (axial) {
      for (int y = -2 * s; y < 0; ++y) {
        int x = -1 - (abs(y) % 2);
        g.edge(x, y, x == -2 ? 1 : 3);
      }
      g.root(0, 0, 0);
      g.root(0, -2 * s, 0);
    } else {
      for (int i = 0; i < s; ++i) {
        g.edge(-1 - i, -1 + i, 4);
        g.edge(-2 - i, -1 + i, 2);
      }
      g.root(0, 0, 1);
      g.root(-s, s, 1);
    }
    return g;
  }
  void smallChamber(int s) const {
    auto g = chamber(s);
    for (int t = 1; t <= 2 * s - 3; ++t)
      g.step(t == 1 ? (axial ? 7 : 2) : -1);
    verify(g, 2 * s - 3, 0, 0, true);
  }
  void firstBlock(int s) const {
    auto g = chamber(s);
    for (int t = 1; t <= period; ++t)
      g.step();
    verify(g, period, axial ? period / 2 : 0, 0, false);
  }
};

// Cyclic sequence containing every binary word of the specified length.
void deBruijn(int t, int p, int n, vector<int> &a, vector<int> &seq) {
  if (t > n) {
    if (n % p == 0)
      seq.insert(seq.end(), a.begin() + 1, a.begin() + p + 1);
    return;
  }
  a[t] = a[t - p];
  deBruijn(t + 1, p, n, a, seq);
  for (int j = a[t - p] + 1; j < 2; ++j) {
    a[t] = j;
    deBruijn(t + 1, t, n, a, seq);
  }
}
int main(int argc, char **argv) {
  int period = argc > 1 ? atoi(argv[1]) : 16;
  if (period < 16 || (period & (period - 1)) || period > 16384)
    return 2;
  bool smallOnly = argc >= 3 && string(argv[2]) == "--small-only";
  for (bool axial : {true, false}) {
    Check c{axial, period};
    // Radius one per tick, plus one coarse neighbour when labels are assigned.
    int radius = 2 * period / c.spacing() + 1;
    int n = 2 * radius + 1;
    vector<int> a(n + 1), seq;
    deBruijn(1, 1, n, a, seq);
    assert((int)seq.size() == (1 << n));
    for (int s = 2; s <= period / 2; s *= 2)
      c.smallChamber(s);
    if (smallOnly) {
      cout << "small chambers passed, period " << period << endl;
      continue;
    }
    for (int s = period / 2; s <= 4 * period; s *= 2)
      c.firstBlock(s);
    // Evaluate neighbouring output periods together, with the same halos.
    vector<bool> covered(1 << n);
    for (int offset = 0; offset < (int)seq.size(); offset += 16) {
      int cells = min(16, (int)seq.size() - offset);
      vector<int> bits;
      for (int j = -radius; j < cells + radius; ++j)
        bits.push_back(seq[(offset + j + (int)seq.size()) % seq.size()]);
      for (int j = 0; j < cells; ++j) {
        int word = 0;
        for (int k = 0; k < n; ++k)
          word = 2 * word + bits[j + k];
        covered[word] = true;
      }
      c.tile(bits, -radius, cells);
    }
    assert(count(covered.begin(), covered.end(), true) == (1 << n));
    cout << (axial ? "straight" : "sloping") << " period " << period << ": "
         << (1 << n) << " windows passed" << endl;
  }
}
