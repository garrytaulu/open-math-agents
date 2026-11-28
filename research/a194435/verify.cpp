// Reproduce OEIS A194435 from the growth rule, with no data-driven growth steps.
// Build: c++ -std=c++17 -O2 verify.cpp -o verify
// Run: ./verify 2049 > counts.tsv
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

struct Edge {
    int x, y, dir;  // destination and direction of travel
};
constexpr std::array<int,8> dx{1,1,0,-1,-1,-1,0,1};
constexpr std::array<int,8> dy{0,1,1,1,0,-1,-1,-1};

int main(int argc, char** argv) {
    int limit = argc == 2 ? std::stoi(argv[1]) : 257;
    if (limit < 1 || limit > 4097) throw std::invalid_argument("choose stages 1 through 4097");
    const int side = 2 * limit + 5;
    auto position = [=](int x, int y) { return (y+limit+2)*side + x+limit+2; };
    std::vector<unsigned char> occupied(side*side), arrivals(side*side), segmentMask(side*side);
    auto key = [&](Edge e) {
        int startX = e.x - dx[e.dir], startY = e.y - dy[e.dir];
        return std::make_pair(position(std::min(e.x,startX),std::min(e.y,startY)), e.dir%4);
    };
    std::vector<Edge> current;
    for (int d : {1,3,5,7}) current.push_back({dx[d],dy[d],d});
    occupied[position(0,0)] = true;
    std::cout << "stage\tadded\tfrom_outermost_lines\n0\t0\t0\n";
    for (int stage=1; stage<=limit; ++stage) {
        int outer = 0;
        for (Edge e : current) {
            int x = e.x - dx[e.dir], y = e.y - dy[e.dir];
            if (std::max(std::abs(x),std::abs(y)) == stage-1) ++outer;
            auto [cell,slope] = key(e);
            segmentMask[cell] |= 1<<slope;
            ++arrivals[position(e.x,e.y)];
        }
        std::cout << stage << '\t' << current.size() << '\t' << outer << '\n';
        if (stage==limit) break;
        std::map<std::pair<int,int>,Edge> proposals;
        for (Edge e : current) {
            int tip = position(e.x,e.y);
            if (occupied[tip] || arrivals[tip]!=1) continue;
            for (int d : {(e.dir+7)%8,(e.dir+1)%8}) {
                Edge next{e.x+dx[d],e.y+dy[d],d};
                proposals.emplace(key(next),next); // two proposals for one stick count once
            }
        }
        for (Edge e : current) {
            int tip = position(e.x,e.y);
            occupied[tip] = true;
            arrivals[tip] = 0;
        }
        current.clear();
        for (auto const& [segment,e] : proposals) {
            auto [cell,slope] = segment;
            if (segmentMask[cell] & (1<<slope)) continue;
            // The two diagonals in a single unit square cross in their interiors.
            if (slope%2 == 1) {
                int opposite = 4-slope;
                if ((segmentMask[cell] & (1<<opposite)) || proposals.count({cell,opposite})) continue;
            }
            current.push_back(e);
        }
    }
}
