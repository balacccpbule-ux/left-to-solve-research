#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>

using Support=std::array<int,7>;
using Pattern=std::vector<std::uint32_t>;
static std::array<std::pair<int,int>,28> pairs;
static std::array<int,5> signs={4,8,12,20,28};
static std::array<std::uint32_t,5> negative_pairs{};
static std::array<std::map<Pattern,Support>,5> found;
static long long count=0;

void inspect(const Support&e) {
    ++count;
    std::array<std::uint32_t,65> sums{};
    for(int k=0;k<28;++k) {
        auto [i,j]=pairs[k];
        sums[e[i]+e[j]]|=std::uint32_t(1)<<k;
    }
    for(int s=0;s<5;++s) {
        Pattern pattern;
        int forced=0;
        bool valid=true;
        for(auto group:sums) {
            if(!group)continue;
            if(!(group&~negative_pairs[s])){valid=false;break;}
            forced+=!(group&negative_pairs[s]);
            if(forced>9){valid=false;break;}
            pattern.push_back(group);
        }
        if(valid){std::sort(pattern.begin(),pattern.end());found[s].try_emplace(pattern,e);}
    }
}

void enumerate(Support&e,int index,int first) {
    if(index==7){inspect(e);return;}
    for(int x=first;x<=32-(6-index);++x){e[index]=x;enumerate(e,index+1,x+1);}
}

int main(int argc,char**argv) {
    if(argc!=2)return 1;
    int k=0;
    for(int i=0;i<7;++i)for(int j=i;j<7;++j)pairs[k++]={i,j};
    for(int s=0;s<5;++s)for(int k=0;k<28;++k){
        auto [i,j]=pairs[k];
        if(((signs[s]>>i)&1)!=((signs[s]>>j)&1))negative_pairs[s]|=std::uint32_t(1)<<k;
    }
    Support e{};enumerate(e,1,1);
    for(int s=0;s<5;++s){
        std::ofstream out(std::string(argv[1])+"/seven-bounded-"+std::to_string(signs[s])+".json");
        out<<"{\"supports\":"<<count<<",\"patterns\":[";
        bool first=true;
        for(const auto&[pattern,support]:found[s]){
            if(!first)out<<',';first=false;
            out<<"{\"groups\":[";
            for(int i=0;i<int(pattern.size());++i)out<<(i?",":"")<<pattern[i];
            out<<"]}";
        }
        out<<"]}\n";
        std::cout<<"mask "<<signs[s]<<", supports "<<count<<", modes "<<found[s].size()<<'\n';
    }
}
