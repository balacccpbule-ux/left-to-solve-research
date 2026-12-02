#include <gmp.h>
#include <thread>
#include <mutex>
#include <condition_variable>
#include <deque>
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstring>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

struct Big {
    mpz_t z;
    Big(){mpz_init(z);} Big(unsigned long n){mpz_init_set_ui(z,n);}
    Big(const Big& b){mpz_init_set(z,b.z);} Big(Big&& b) noexcept {mpz_init(z);mpz_swap(z,b.z);}
    ~Big(){mpz_clear(z);} Big& operator=(const Big& b){mpz_set(z,b.z);return *this;}
};
static std::array<int,10000> sums;
static std::vector<Big> powers;
static int limit;
static std::mutex output_mutex;
template<class F> void parallel_for(int count,int workers,F body){
 std::atomic<int> next(0);std::vector<std::thread> pool;
 for(int i=0;i<workers;i++)pool.emplace_back([&](){for(int j;(j=next.fetch_add(1))<count;)body(j);});
 for(auto& t:pool)t.join();
}

static std::ofstream roots_file;
static std::vector<long long> high_count,low_count;
static bool weight(const mpz_t value,int budget) {
    Big work;mpz_set(work.z,value);
    while(mpz_sgn(work.z)){
        unsigned long rem=mpz_tdiv_q_ui(work.z,work.z,10000);
        budget-=sums[rem];if(budget<0)return false;
    }
    return budget==0;
}
static void root_hit(const mpz_t root,int digits,bool high){
    std::vector<char> buffer(mpz_sizeinbase(root,10)+2);
    char* s=mpz_get_str(buffer.data(),10,root);
    { std::lock_guard<std::mutex> lock(output_mutex); roots_file<<(high?'H':'L')<<' '<<digits<<' '<<s<<'\n';
      (high?high_count[digits]:low_count[digits])++; }

}
static void high_digit(int d){
    const Big& base=powers[d];
    Big prefix,start,last,root,tail,outer,middle,inner;
    auto test=[&](int mass){
        mpz_mul(start.z,prefix.z,base.z);
        mpz_add(last.z,start.z,base.z);
        mpz_cdiv_q_ui(root.z,start.z,9);mpz_sub_ui(root.z,root.z,1);
        mpz_sqrt(root.z,root.z);mpz_add_ui(root.z,root.z,1);mpz_mul_ui(root.z,root.z,3);
        mpz_mul(tail.z,root.z,root.z);
        while(mpz_cmp(tail.z,last.z)<0){
            if(!mpz_divisible_ui_p(root.z,10)){
                mpz_sub(tail.z,tail.z,start.z);
                if(weight(tail.z,9-mass))root_hit(root.z,d,true);
            }
            mpz_add_ui(root.z,root.z,3);mpz_mul(tail.z,root.z,root.z);
        }
    };
    for(int top=d-2;top<=d-1;top++){
        mpz_set(prefix.z,powers[top].z);test(1);
        for(int i=0;i<=top;i++){
            mpz_add(outer.z,powers[top].z,powers[i].z);mpz_set(prefix.z,outer.z);test(2);
            for(int j=i;j<=top;j++){
                mpz_add(middle.z,outer.z,powers[j].z);mpz_set(prefix.z,middle.z);test(3);
                for(int k=j;k<=top;k++){
                    mpz_add(prefix.z,middle.z,powers[k].z);test(4);
                }
            }
        }
    }
}
struct State {int k,remaining,residue3; Big u,q;};
static std::vector<State> extend(const State& s){
    std::vector<State> children;
    int residue=mpz_tdiv_ui(s.u.z,5),current=mpz_tdiv_ui(s.q.z,10);
    for(int digit=0;digit<10;digit++){
        int added=(current+2*residue*digit)%10;
        if(added>s.remaining)continue;
        State t;t.k=s.k+1;t.remaining=s.remaining-added;t.residue3=(s.residue3+digit)%3;
        mpz_mul_ui(t.u.z,powers[s.k].z,digit);mpz_add(t.u.z,t.u.z,s.u.z);
        // q' = floor((q+2*u*digit+digit^2*10^k)/10).
        mpz_mul_ui(t.q.z,s.u.z,2*digit);mpz_add(t.q.z,t.q.z,s.q.z);
        mpz_addmul_ui(t.q.z,powers[s.k].z,digit*digit);mpz_fdiv_q_ui(t.q.z,t.q.z,10);
        children.push_back(std::move(t));
    }
    return children;
}
static void check_low(const State& s){
    if(s.residue3==0 && mpz_cmp(s.u.z,powers[s.k-1].z)>=0 && weight(s.q.z,5+s.remaining))
        root_hit(s.u.z,s.k,false);
}
static void low_all(std::vector<State> frontier,int workers){
    std::deque<State> shared;for(auto& s:frontier)shared.push_back(std::move(s));
    std::mutex mutex;std::condition_variable cv;int active=0;bool done=false;
    std::vector<std::thread> pool;
    for(int worker=0;worker<workers;worker++)pool.emplace_back([&](){
        std::vector<State> pending;
        while(true){
            if(pending.empty()){
                std::unique_lock<std::mutex> lock(mutex);
                cv.wait(lock,[&](){return done||!shared.empty();});
                if(done)return;
                pending.push_back(std::move(shared.front()));shared.pop_front();active++;
            }
            for(int step=0;step<256&&!pending.empty();step++){
                State s=std::move(pending.back());pending.pop_back();check_low(s);
                if(s.k<limit)for(auto& t:extend(s))pending.push_back(std::move(t));
            }
            {
                std::lock_guard<std::mutex> lock(mutex);
                if(pending.empty())active--;
                // Keep at least one local task, and cap shared memory.
                while(pending.size()>1 && shared.size()<10000){
                    shared.push_back(std::move(pending.back()));pending.pop_back();
                }
                if(shared.empty()&&active==0)done=true;
            }
            cv.notify_all();
        }
    });
    for(auto& t:pool)t.join();
}
int main(int argc,char**argv){
 try{
    if(argc!=4)throw std::runtime_error("usage: square_search max_digits threads output_prefix");
    limit=std::stoi(argv[1]);int threads=std::stoi(argv[2]);std::string out=argv[3];
    if(limit<2||threads<1)throw std::runtime_error("invalid limits");
    for(int i=0;i<10000;i++)sums[i]=i?sums[i/10]+i%10:0;
    powers.resize(limit+1);for(int i=0;i<=limit;i++)mpz_ui_pow_ui(powers[i].z,10,i);
    high_count.resize(limit+1);low_count.resize(limit+1);roots_file.open(out+"-roots.txt");
    if(!roots_file)throw std::runtime_error("cannot write roots file");
    auto beginning=std::chrono::steady_clock::now();
    for(int n=1;n<=9;n++)if(sums[n*n]==9&&n*n/10<=4){Big b(n);root_hit(b.z,1,true);}
    std::vector<State> frontier;
    for(int n:{1,2,8,9}){State s;s.k=1;s.remaining=4-n*n%10;s.residue3=n%3;
        mpz_set_ui(s.u.z,n);mpz_set_ui(s.q.z,n*n/10);frontier.push_back(std::move(s));}
    for(int k=1;k<std::min(limit,5);k++){
        std::vector<State> next;
        for(const auto&s:frontier){check_low(s);for(auto&t:extend(s))next.push_back(std::move(t));}
        frontier=std::move(next);
    }
    low_all(std::move(frontier),threads);
    std::cout<<"low done, starting high up to "<<limit<<std::endl;
    parallel_for(limit-1,threads,[&](int task){int d=task+2;
        high_digit(d);
        {std::lock_guard<std::mutex> lock(output_mutex);std::cout<<"completed digits "<<d<<" high "<<high_count[d]<<" low "<<low_count[d]<<std::endl;}
    });
    roots_file.close();std::ofstream counts(out+"-counts.tsv");counts<<"digits\thigh\tlow\ttotal\n";
    long long total=0;for(int d=1;d<=limit;d++){counts<<d<<'\t'<<high_count[d]<<'\t'<<low_count[d]<<'\t'<<high_count[d]+low_count[d]<<'\n';total+=high_count[d]+low_count[d];}
    std::cout<<"total "<<total<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-beginning).count()<<std::endl;
 }catch(const std::exception&e){std::cerr<<e.what()<<std::endl;return 1;}
}
