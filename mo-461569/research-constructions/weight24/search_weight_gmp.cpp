#include <gmpxx.h>

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <memory>
#include <array>
#include <condition_variable>
#include <deque>
#include <string>
#include <thread>
#include <vector>

struct Geometry {
    std::vector<int> positions{0}, sums{0};

    std::shared_ptr<const Geometry> extend(int position, int carry_budget) const {
        auto next=std::make_shared<Geometry>();
        next->positions=positions;
        next->positions.push_back(position);
        std::vector<int> additions;
        additions.reserve(positions.size()+1);
        for(int p:positions)additions.push_back(p+position);
        additions.push_back(2*position);
        next->sums.clear();
        std::set_union(sums.begin(),sums.end(),additions.begin(),additions.end(),
                       std::back_inserter(next->sums));
        std::array<int,8> largest{};
        for(std::size_t i=1;i<next->sums.size();++i) {
            int gap=next->sums[i]-next->sums[i-1];
            for(int& saved:largest)if(gap>saved)std::swap(gap,saved);
        }
        int minimum_span=next->sums.back()-next->sums.front();
        for(int gap:largest)minimum_span-=gap;
        if(minimum_span>carry_budget)return nullptr;
        return next;
    }
};

struct State {
    int digits, free, remaining, extra;
    mpz_class root, residual;
    std::shared_ptr<const Geometry> geometry;
    int last_nonzero;
};

struct Result {
    std::uint64_t nodes = 0;
    std::array<std::uint64_t,64> histogram{};
    std::array<std::uint64_t,5> free_histogram{};
    std::vector<std::string> hits;
};

struct Search {
    int target_weight, cutoff, minimum_nonzero, split_depth, carry_budget;
    bool high, geometric;
    std::vector<mpz_class> powers;
    std::vector<std::vector<mpz_class>> multiples;
    std::vector<State> jobs;
    Result prefix;
    std::deque<State> pending;
    std::mutex queue_mutex;
    std::condition_variable available;
    std::atomic<int> waiting{0};
    std::atomic<std::uint64_t> visited{0};
    int active=0;
    bool finished=false;

    bool enqueue(const State& state) {
        if(waiting.load(std::memory_order_relaxed)==0)return false;
        std::lock_guard<std::mutex> lock(queue_mutex);
        if(pending.size()>=static_cast<std::size_t>(waiting.load(std::memory_order_relaxed)))return false;
        pending.push_back(state);
        available.notify_one();
        return true;
    }

    Search(int weight, int limit, int rmin, bool hi, bool geometry)
        : target_weight(weight), cutoff(limit), minimum_nonzero(rmin),
          split_depth(std::min(10,limit)), high(hi), geometric(geometry), powers(limit+2),
          multiples(limit+2,std::vector<mpz_class>(6)) {
        carry_budget=(weight*weight-9)/9;
        powers[0]=1;
        for(int k=1;k<=limit+1;++k) powers[k]=powers[k-1]*10;
        for(int k=0;k<=limit+1;++k)
            for(int d=0;d<=5;++d) multiples[k][d]=powers[k]*d;
    }

    static bool weight_is(const mpz_class& value, int weight) {
        if(value<0 || weight<0) return false;
        static const std::array<int,10000> chunk_weights=[] {
            std::array<int,10000> weights{};
            for(int i=1;i<10000;++i)weights[i]=weights[i/10]+i%10;
            return weights;
        }();
        mpz_class rest=value;
        while(rest!=0) {
            unsigned long chunk=mpz_tdiv_q_ui(rest.get_mpz_t(),rest.get_mpz_t(),10000);
            weight-=chunk_weights[chunk];
            if(weight<0)return false;
        }
        return weight==0;
    }

    bool high_can_extend(const mpz_class& root, const mpz_class& residual,
                         int free, int remaining, int digits) const {
        if(remaining==0 || residual<0)return true;
        if(remaining>=5)return residual*10<multiples[digits][free];
        mpz_class correction=powers[digits]-2*remaining*root;
        if(correction<0)correction=0;
        return residual*10<multiples[digits][free]+correction;
    }

    void visit(const State& s, Result& result, bool seed) {
        if(seed && s.digits>=split_depth) {
            jobs.push_back(s);
            return;
        }
        ++result.nodes;
        if((result.nodes&65535)==0)visited.fetch_add(65536,std::memory_order_relaxed);
        if(s.remaining<64)++result.histogram[s.remaining];
        ++result.free_histogram[s.free];
        if(s.remaining==0) {
            bool valid;
            if(high) valid=mpz_fdiv_ui(s.root.get_mpz_t(),10)!=0 &&
                          s.residual>=0 && s.residual<powers[s.digits] &&
                          weight_is(s.residual,5+s.free);
            else valid=s.root>=powers[s.digits-1] && weight_is(s.residual,5+s.free);
            if(valid)result.hits.push_back(s.root.get_str());
            return;
        }
        if(s.digits==cutoff)return;
        if(target_weight>6) {
            int gap=s.digits-s.last_nonzero-1;
            int future=cutoff-s.digits;
            // Every possible completion then has three disjoint square blocks.
            if(high && gap>=s.last_nonzero+2 && future<=gap)return;
            if(!high && gap>=s.last_nonzero+1 && future<gap)return;
        }
        // With one remaining unit, all further zeros beyond this gap make
        // the three square blocks disjoint. Two-block roots have weight 3 or 6.
        if(target_weight>6 && s.remaining==1 && s.digits>=2*(s.last_nonzero+1))return;
        const int cap=std::min({9,s.remaining,s.extra+1});
        if(high && !high_can_extend(s.root,s.residual,s.free,s.remaining,s.digits))return;
        if(high && target_weight>6 && s.free==0 && s.residual>=0) {
            // A positive next root digit overshoots sqrt(H*B), and no further
            // digit can then remain under the fixed high-half boundary.
            if(s.remaining>cap)return;
            if(s.digits-s.last_nonzero-1>=s.last_nonzero+2)return;
        }
        if(!high && s.free==0) {
            if(mpz_odd_p(s.residual.get_mpz_t()))return;
            bool unique=cap<=4;
            bool can_drop_five=s.remaining!=5 || s.root<powers[s.digits-1];
            bool odd_continuation=s.digits>=2 && mpz_odd_p(s.root.get_mpz_t()) && can_drop_five;
            if(s.residual==0 && (unique || odd_continuation))return;
            if(s.residual!=0 && mpz_fdiv_ui(s.residual.get_mpz_t(),10)==0 &&
               (unique || (odd_continuation && mpz_fdiv_ui(s.residual.get_mpz_t(),100)==0))) {
                static const mpz_class ten=10;
                mpz_class reduced;
                unsigned long zeros=mpz_remove(reduced.get_mpz_t(),s.residual.get_mpz_t(),ten.get_mpz_t());
                if(!unique){--zeros;reduced*=10;}
                if(zeros>=static_cast<unsigned long>(cutoff-s.digits))return;
                State jumped=s;
                jumped.digits+=static_cast<int>(zeros);
                jumped.residual=std::move(reduced);
                visit(jumped,result,seed);
                return;
            }
        }
        if(high && target_weight>6 && s.free==0 && s.residual<0 &&
           s.digits-s.last_nonzero-1>=s.last_nonzero+2) {
            // This conservative decimal size difference guarantees
            // 10^j*|R|<=p for every skipped j. Positive next digits overshoot,
            // can only end immediately, and are excluded by the root gap.
            long zeros=static_cast<long>(mpz_sizeinbase(s.root.get_mpz_t(),10))-
                       static_cast<long>(mpz_sizeinbase(s.residual.get_mpz_t(),10))-2;
            if(zeros>0) {
                if(zeros>=cutoff-s.digits)return;
                State jumped=s;
                jumped.digits+=static_cast<int>(zeros);
                jumped.root*=powers[zeros];
                jumped.residual*=powers[zeros];
                jumped.residual*=powers[zeros];
                visit(jumped,result,seed);
                return;
            }
        }
        if(high && s.residual<0) {
            const int tail=cap+1;
            if(100*s.residual+20*tail*s.root+tail*tail<=0)return;
        }
        const int k=s.digits+1;
        std::shared_ptr<const Geometry> extended;
        if(cap>=1 && geometric)extended=s.geometry->extend(s.digits,carry_budget);
        if(high) {
            mpz_class root=s.root*10;
            mpz_class r=s.residual*100;
            const mpz_class step=s.root*20;
            for(int v=0;v<=cap;++v) {
                if(v>0 && geometric && !extended)break;
                mpz_class upper=r+2*root;
                for(int d=0;d<=s.free;++d) {
                    // -2*root <= r-d*B < B, with B=10^(k).
                    if(upper<multiples[k][d])break;
                    if(r>=multiples[k][d+1])continue;
                    State child{k,s.free-d,s.remaining-v,
                                s.extra-std::max(v-1,0),root,r-multiples[k][d],v?extended:s.geometry,
                                v?s.digits:s.last_nonzero};
                    if(!high_can_extend(child.root,child.residual,child.free,child.remaining,k))continue;
                    if(seed || !enqueue(child))visit(child,result,seed);
                }
                r+=step+2*v+1;
                ++root;
            }
        } else {
            const int last=mpz_fdiv_ui(s.root.get_mpz_t(),5);
            const int first=mpz_fdiv_ui(s.residual.get_mpz_t(),10);
            for(int v=0;v<=cap;++v) {
                if(v>0 && geometric && !extended)break;
                const int added=(first+2*last*v)%10;
                if(added>s.free)continue;
                State child{k,s.free-added,s.remaining-v,s.extra-std::max(v-1,0),
                            s.root+v*powers[s.digits],
                            s.residual+v*(2*s.root+v*powers[s.digits]),v?extended:s.geometry,
                            v?s.digits:s.last_nonzero};
                mpz_tdiv_q_ui(child.residual.get_mpz_t(),child.residual.get_mpz_t(),10);
                if(child.free==0 && child.remaining>0 && mpz_odd_p(child.residual.get_mpz_t()))continue;
                if(seed || !enqueue(child))visit(child,result,seed);
            }
        }
    }

    Result run(int threads) {
        if(high) {
            for(int p=1;p<=std::min(9,target_weight);++p)
                for(int h=0;h<=4;++h)
                    if(p-1<=target_weight-minimum_nonzero && p*p-10*h<10 && (p+1)*(p+1)>10*h) {
                        State s{1,4-h,target_weight-p,target_weight-minimum_nonzero-p+1,p,p*p-10*h,std::make_shared<Geometry>(),0};
                        visit(s,prefix,true);
                    }
        } else {
            for(int p:{1,2,8,9})
                if(p<=target_weight && p-1<=target_weight-minimum_nonzero) {
                    State s{1,4-p*p%10,target_weight-p,target_weight-minimum_nonzero-p+1,p,p*p/10,std::make_shared<Geometry>(),0};
                    visit(s,prefix,true);
                }
        }
        for(auto& job:jobs)pending.push_back(std::move(job));
        jobs.clear();
        std::vector<Result> results(threads);
        std::vector<std::thread> workers;
        for(int w=0;w<threads;++w)workers.emplace_back([&,w] {
            while(true) {
                State task;
                {
                    std::unique_lock<std::mutex> lock(queue_mutex);
                    while(pending.empty() && !finished) {
                        if(active==0){finished=true;available.notify_all();break;}
                        ++waiting;
                        available.wait(lock);
                        --waiting;
                    }
                    if(finished)break;
                    task=std::move(pending.front());
                    pending.pop_front();
                    ++active;
                }
                visit(task,results[w],false);
                {
                    std::lock_guard<std::mutex> lock(queue_mutex);
                    --active;
                    if(pending.empty() && active==0) {
                        finished=true;
                        available.notify_all();
                    }
                }
            }
        });
        int progress_ticks=0;
        while(true) {
            {
                std::lock_guard<std::mutex> lock(queue_mutex);
                if(finished)break;
            }
            std::this_thread::sleep_for(std::chrono::milliseconds(100));
            if((++progress_ticks)%100==0)std::cerr<<"progress nodes >= "<<visited.load(std::memory_order_relaxed)<<"\n";
        }
        for(auto& thread:workers)thread.join();
        Result all=prefix;
        for(auto& result:results) {
            all.nodes+=result.nodes;
            for(int i=0;i<64;++i)all.histogram[i]+=result.histogram[i];
            for(int i=0;i<5;++i)all.free_histogram[i]+=result.free_histogram[i];
            all.hits.insert(all.hits.end(),result.hits.begin(),result.hits.end());
        }
        std::sort(all.hits.begin(),all.hits.end(),[](const auto& a,const auto& b) {
            return a.size()!=b.size()?a.size()<b.size():a<b;
        });
        return all;
    }
};

int main(int argc,char**argv) {
    if(argc!=6 && argc!=7) {
        std::cerr<<"usage: search_weight_gmp weight digits hi|lo min_nonzero threads [geometry]\n";
        return 2;
    }
    int weight=std::stoi(argv[1]), digits=std::stoi(argv[2]);
    int rmin=std::stoi(argv[4]),threads=std::stoi(argv[5]);
    std::string side=argv[3];
    if(weight<1 || digits<1 || rmin<0 || threads<1 || threads>6 || (side!="hi" && side!="lo"))return 2;
    const auto start=std::chrono::steady_clock::now();
    Search search(weight,digits,rmin,side=="hi",argc==7 && std::stoi(argv[6])!=0);
    Result result=search.run(threads);
    const double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout<<"weight="<<weight<<" digits="<<digits<<" side="<<side<<" rmin="<<rmin
             <<" nodes="<<result.nodes<<" hits="<<result.hits.size()<<" seconds="<<seconds<<"\n";
    for(const auto& hit:result.hits)std::cout<<hit<<"\n";
    std::cout<<"remaining histogram";
    for(int i=0;i<=std::min(weight,63);++i)std::cout<<" "<<i<<":"<<result.histogram[i];
    std::cout<<"\n";
    std::cout<<"free histogram";
    for(int i=0;i<5;++i)std::cout<<" "<<i<<":"<<result.free_histogram[i];
    std::cout<<"\n";
}
