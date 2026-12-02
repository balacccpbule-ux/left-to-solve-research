#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>

using Support = std::array<int,6>;
using Pattern = std::vector<std::uint32_t>;

struct Collection {
    std::map<Pattern,Support> patterns;
    long long supports = 0;
};

static std::array<std::pair<int,int>,21> pairs;

static void examine(const Support& e, int negative, Collection& collection) {
    ++collection.supports;
    std::array<std::uint32_t,161> sums{};
    std::uint32_t negative_pairs=0;
    for (int k=0;k<21;++k) {
        auto [i,j]=pairs[k];
        sums[e[i]+e[j]] |= std::uint32_t(1)<<k;
        if (((negative>>i)&1)!=((negative>>j)&1))
            negative_pairs |= std::uint32_t(1)<<k;
    }
    Pattern pattern;
    int positive_count=0;
    for (auto mask:sums) {
        if (!mask) continue;
        if (!(mask & ~negative_pairs)) return;
        if (!(mask & negative_pairs)) ++positive_count;
        pattern.push_back(mask);
    }
    if (positive_count>9) return;
    // The order of output exponents is irrelevant to coefficient weights.
    std::sort(pattern.begin(),pattern.end());
    collection.patterns.try_emplace(pattern,e);
}

static void write(const char* path,const Collection& collection,int negative) {
    std::ofstream out(path);
    out << "{\"negative\":" << negative << ",\"supports\":" << collection.supports
        << ",\"patterns\":[";
    bool first=true;
    for (const auto& [pattern,support]:collection.patterns) {
        if (!first) out << ',';
        first=false;
        out << "{\"support\":[";
        for (int i=0;i<6;++i) out << (i?",":"") << support[i];
        out << "],\"groups\":[";
        for (int i=0;i<int(pattern.size());++i) out << (i?",":"") << pattern[i];
        out << "]}";
    }
    out << "]}\n";
}

int main(int argc,char**argv) {
    if (argc!=2) return 1;
    const std::string directory=argv[1];
    int count=0;
    for(int i=0;i<6;++i) for(int j=i;j<6;++j) pairs[count++]={i,j};
    Collection one,two;
    // The earliest negative contribution forces e[2]=2*e[1].
    for (int u=1;2*u+3<=80;++u)
      for (int v=2*u+1;v+2<=80;++v)
        for (int w=v+1;w+1<=80;++w) {
            for (int z=w+1;z<=80;++z)
                examine({0,u,2*u,v,w,z},1<<2,one);
            // With both internal coefficients negative, the last negative
            // contribution forces e[3]+e[5]=2*e[4].
            int z=2*w-v;
            if (z<=80) examine({0,u,2*u,v,w,z},(1<<2)|(1<<3),two);
        }
    write((directory+"/one-negative-patterns.json").c_str(),one,1<<2);
    write((directory+"/two-negative-patterns.json").c_str(),two,(1<<2)|(1<<3));
    std::cout << "one negative: " << one.supports << " supports, " << one.patterns.size()
              << " viable equality patterns\ntwo negatives: " << two.supports << " supports, "
              << two.patterns.size() << " viable equality patterns\n";
}
