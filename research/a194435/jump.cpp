#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

// A leaf stores the occupied vertex (bit 0), previously placed NE and SE
// diagonals of its northeast square (bits 1, 2), and an exposed incoming
// direction plus one (bits 3 and up). The origin uses a one-shot seed flag.
// Quadrants are ordered SW, SE, NW, NE. Every history is immutable.
using namespace std;
using Quad = array<int, 4>;
struct QHash {
    size_t operator()(const Quad &a) const noexcept {
        uint64_t h = 135721;
        for (int x : a)
            h = (h ^ (unsigned)x) * 1099511628211ULL;
        return h ^ (h >> 29);
    }
};
struct Node {
    Quad children;
    int level;
    bool live;
    int crop = -1;
    int jump = -1;
    int halfJump = -1;
};
vector<Node> nodes;
unordered_map<Quad, int, QHash> nodeIndex;
vector<int> emptyNodes;
int internNode(Quad children) {
    auto [it, added] = nodeIndex.try_emplace(children, nodes.size());
    if (added)
        nodes.push_back({children, nodes[children[0]].level + 1,
                         nodes[children[0]].live || nodes[children[1]].live ||
                             nodes[children[2]].live || nodes[children[3]].live});
    return it->second;
}
int emptyNode(int l) {
    while ((int)emptyNodes.size() <= l) {
        int n = emptyNodes.back();
        emptyNodes.push_back(internNode({n, n, n, n}));
    }
    return emptyNodes[l];
}
int centralHalf(int n) {
    if (nodes[n].crop < 0) {
        auto children = nodes[n].children;
        int r = internNode({nodes[children[0]].children[3], nodes[children[1]].children[2],
                            nodes[children[2]].children[1], nodes[children[3]].children[0]});
        nodes[n].crop = r;
    }
    return nodes[n].crop;
}
const int deltaX[] = {1, 1, 0, -1, -1, -1, 0, 1}, deltaY[] = {0, 1, 1, 1, 0, -1, -1, -1};
bool proposes(int cell, int d) {
    int v = cell >> 3;
    if (v == 9)
        return d % 2 == 1;
    return v && ((d + 1) % 8 == v - 1 || (d + 7) % 8 == v - 1);
}
int nextCell(int a[4][4], int x, int y) {
    auto proposedEdge = [&](int u, int v, int d) {
        return proposes(a[v][u], d) || proposes(a[v + deltaY[d]][u + deltaX[d]], (d + 4) % 8);
    };
    auto newDiagonal = [&](int u, int v, int slope) {
        int old = a[v][u];
        int other = slope == 1 ? 4 : 2;
        bool up = proposedEdge(u, v, 1), down = proposedEdge(u, v + 1, 7);
        return !(old & other) && (slope == 1 ? (up && !down) : (down && !up));
    };
    int cell = a[y][x], count = 0, toward = 0;
    for (int d = 0; d < 8; d++) {
        if (!proposedEdge(x, y, d))
            continue;
        if (d % 2 && !newDiagonal(min(x, x + deltaX[d]), min(y, y + deltaY[d]), d % 4))
            continue;
        ++count;
        toward = (d + 4) % 8;
    }
    int result = cell & 7;
    if (count) {
        if (!(cell & 1) && count == 1)
            result |= (toward + 1) << 3;
        result |= 1;
    }
    if (newDiagonal(x, y, 1))
        result |= 2;
    if (newDiagonal(x, y, 3))
        result |= 4;
    return result;
}
// Return the central half after 2^(level-2) ticks. For a top-level
// half jump, crop the first nine tiles without advancing, then use the
// four standard jumps. A tile without tips has stationary history.
int advance(int n, bool halfJump = false) {
    int cached = halfJump ? nodes[n].halfJump : nodes[n].jump;
    if (cached >= 0)
        return cached;
    if (!nodes[n].live)
        return centralHalf(n);
    auto children = nodes[n].children;
    int l = nodes[n].level, ans;
    if (l == 2) {
        int a[4][4];
        for (int y = 0; y < 4; y++)
            for (int x = 0; x < 4; x++)
                a[y][x] = nodes[children[x / 2 + 2 * (y / 2)]].children[x % 2 + 2 * (y % 2)];
        ans = internNode(
            {nextCell(a, 1, 1), nextCell(a, 2, 1), nextCell(a, 1, 2), nextCell(a, 2, 2)});
    } else {
        int g[3][3];
        for (int y = 0; y < 3; ++y)
            for (int x = 0; x < 3; ++x) {
                if (!(x % 2 || y % 2))
                    g[y][x] = children[x / 2 + 2 * (y / 2)];
                else {
                    Quad t;
                    for (int j = 0; j < 2; j++)
                        for (int i = 0; i < 2; i++)
                            t[i + 2 * j] = nodes[children[(x + i) / 2 + 2 * ((y + j) / 2)]]
                                               .children[(x + i) % 2 + 2 * ((y + j) % 2)];
                    g[y][x] = internNode(t);
                }
                g[y][x] = halfJump ? centralHalf(g[y][x]) : advance(g[y][x]);
            }
        Quad t;
        for (int y = 0; y < 2; y++)
            for (int x = 0; x < 2; x++)
                t[x + 2 * y] =
                    advance(internNode({g[y][x], g[y][x + 1], g[y + 1][x], g[y + 1][x + 1]}));
        ans = internNode(t);
    }
    if (halfJump) {
        nodes[n].halfJump = ans;
    } else {
        nodes[n].jump = ans;
    }
    return ans;
}
int singleCell(int l, int64_t x, int64_t y, int val) {
    if (!l)
        return val;
    int64_t h = 1LL << (l - 1);
    Quad children;
    children.fill(emptyNode(l - 1));
    children[(x >= h) + 2 * (y >= h)] = singleCell(l - 1, x % h, y % h, val);
    return internNode(children);
}
void collectTips(int n, int64_t x, int64_t y, vector<array<int64_t, 3>> &tips) {
    if (!nodes[n].live)
        return;
    if (nodes[n].level == 0) {
        tips.push_back({x, y, (n >> 3) - 1});
        return;
    }
    int64_t h = 1LL << (nodes[n].level - 1);
    for (int i = 0; i < 4; i++)
        collectTips(nodes[n].children[i], x + h * (i % 2), y + h * (i / 2), tips);
}
int lookup(int root, int64_t x, int64_t y) {
    int n = root;
    for (int level = nodes[root].level; level > 0; --level) {
        int64_t bit = int64_t(1) << (level - 1);
        n = nodes[n].children[bool(x & bit) + 2 * bool(y & bit)];
    }
    return n;
}
int main(int argc, char **argv) {
    int kmax = argc >= 2 ? atoi(argv[1]) : 12;
    if (kmax < 1 || kmax > 24)
        return 1;
    for (int i = 0; i < 80; i++) {
        nodes.push_back({{}, 0, i >= 8});
    }
    emptyNodes.push_back(0);
    for (int k = 1; k <= kmax; k++) {
        int64_t N = 1LL << k;
        int l = k + 3;
        int root = singleCell(l, 4 * N, 4 * N, 73);
        int v = advance(root, true);
        vector<array<int64_t, 3>> tips;
        collectTips(v, -2 * N, -2 * N, tips);
        vector<array<int64_t, 3>> expected;
        for (int d : {0, 2, 4, 6})
            for (int side : {-1, 1})
                expected.push_back({N * deltaX[d] + side * (N / 2) * deltaY[d],
                                    N * deltaY[d] + side * (N / 2) * deltaX[d], d});
        sort(tips.begin(), tips.end());
        sort(expected.begin(), expected.end());
        cout << k << " " << N << " " << tips.size() << " "
             << (tips == expected ? "PASS" : "FAIL") << " " << nodes.size() << endl;
        if (tips != expected)
            return 2;
        if (argc == 3 && k == kmax && k <= 8 && string(argv[2]) == "--dump") {
            for (int64_t y = -N - 1; y <= N + 1; y++)
                for (int64_t x = -N - 1; x <= N + 1; x++) {
                    int cell = lookup(v, x + 2 * N, y + 2 * N);
                    if (cell)
                        cout << "cell " << x << " " << y << " " << cell << "\n";
                }
        }
    }
}
