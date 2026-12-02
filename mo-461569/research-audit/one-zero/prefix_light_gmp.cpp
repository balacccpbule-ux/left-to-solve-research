#include <gmp.h>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <deque>
#include <fstream>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

struct Big {
    mpz_t z;
    Big() { mpz_init(z); }
    Big(const Big& other) { mpz_init_set(z, other.z); }
    Big(Big&& other) noexcept { mpz_init(z); mpz_swap(z, other.z); }
    ~Big() { mpz_clear(z); }
    Big& operator=(const Big& other) { mpz_set(z, other.z); return *this; }
};
struct State {
    int depth;
    int remaining;
    int zeros;
    Big root;
    Big residual;
};
struct Statistics {
    unsigned long long visited = 0;
    unsigned long long zero_budget = 0;
    unsigned long long interval_tests = 0;
    int maximum_depth = 0;
};
static int target;
static int zero_limit;
static std::vector<Big> ten;
static std::mutex witness_mutex;
static std::atomic<bool> found(false);
static std::string witness_root;
static std::string witness_high;
static std::atomic<int> deepest_depth(0);
static std::string deepest_root;
static std::string deepest_high;

static std::string decimal(const mpz_t value) {
    std::vector<char> buffer(mpz_sizeinbase(value, 10) + 2);
    mpz_get_str(buffer.data(), 10, value);
    return buffer.data();
}
static void record_witness(const mpz_t root, const mpz_t high) {
    std::lock_guard<std::mutex> lock(witness_mutex);
    if (!found.load()) {
        witness_root = decimal(root);
        witness_high = decimal(high);
        found.store(true);
    }
}
static void record_deepest(const mpz_t root, const mpz_t high, int depth) {
    std::lock_guard<std::mutex> lock(witness_mutex);
    if (depth > deepest_depth.load()) {
        deepest_root = decimal(root);
        deepest_high = decimal(high);
        deepest_depth.store(depth);
    }
}
static void recover_high(Big& high, const State& state) {
    mpz_mul(high.z, state.root.z, state.root.z);
    mpz_sub(high.z, high.z, state.residual.z);
    mpz_divexact(high.z, high.z, ten[state.depth].z);
}

// With no digit mass left, the square prefix can only acquire zeros.
// Test the resulting exact root interval directly at an arbitrary depth.
static bool zero_budget_survives(const State& state, const Big& high,
                                 int depth, Statistics& statistics, int save) {
    statistics.interval_tests++;
    Big start, end, lower, upper, prefix, root_limit;
    mpz_mul(start.z, high.z, ten[2 * depth - state.depth].z);
    mpz_add(end.z, start.z, ten[depth].z);
    mpz_sub_ui(end.z, end.z, 1);
    mpz_sqrt(lower.z, start.z);
    mpz_sqrt(upper.z, end.z);
    mpz_mul(root_limit.z, state.root.z, ten[depth - state.depth].z);
    if (mpz_cmp(lower.z, root_limit.z) < 0) mpz_set(lower.z, root_limit.z);
    mpz_add(root_limit.z, root_limit.z, ten[depth - state.depth].z);
    mpz_sub_ui(root_limit.z, root_limit.z, 1);
    if (mpz_cmp(upper.z, root_limit.z) > 0) mpz_set(upper.z, root_limit.z);
    for (; mpz_cmp(lower.z, upper.z) <= 0; mpz_add_ui(lower.z, lower.z, 1)) {
        mpz_fdiv_q(prefix.z, lower.z, ten[depth - state.depth].z);
        if (mpz_cmp(prefix.z, state.root.z) != 0) continue;
        std::string digits = decimal(lower.z);
        if (int(digits.size()) != depth || std::count(digits.begin(), digits.end(), '0') > zero_limit) continue;
        if (save) {
            Big full_high;
            mpz_mul(full_high.z, high.z, ten[depth - state.depth].z);
            if (save == 1) record_witness(lower.z, full_high.z);
            else record_deepest(lower.z, full_high.z, depth);
        }
        return true;
    }
    return false;
}
static void close_zero_budget(const State& state, Statistics& statistics) {
    statistics.zero_budget++;
    Big high;
    recover_high(high, state);
    if (zero_budget_survives(state, high, target, statistics, 1)) {
        statistics.maximum_depth = target;
        return;
    }
    int low = state.depth;
    int high_depth = target;
    while (low + 1 < high_depth) {
        int middle = low + (high_depth - low) / 2;
        if (zero_budget_survives(state, high, middle, statistics, 0)) low = middle;
        else high_depth = middle;
    }
    statistics.maximum_depth = std::max(statistics.maximum_depth, low);
    if (low > deepest_depth.load()) zero_budget_survives(state, high, low, statistics, 2);
}
static std::vector<State> children(const State& state) {
    std::vector<State> result;
    Big next_root, z, upper_value, quotient;
    mpz_mul_ui(next_root.z, state.root.z, 10);
    for (int digit = 0; digit <= 9; digit++) {
        if (digit) mpz_add_ui(next_root.z, next_root.z, 1);
        if (!digit && state.zeros == zero_limit) continue;
        mpz_mul_ui(z.z, state.residual.z, 100);
        mpz_addmul_ui(z.z, state.root.z, 20 * digit);
        mpz_add_ui(z.z, z.z, digit * digit);
        mpz_fdiv_q(quotient.z, z.z, ten[state.depth + 1].z);
        int lower_digit = std::max(0, int(mpz_get_si(quotient.z)));
        mpz_mul_ui(upper_value.z, next_root.z, 2);
        mpz_add(upper_value.z, upper_value.z, z.z);
        mpz_fdiv_q(quotient.z, upper_value.z, ten[state.depth + 1].z);
        int upper_digit = std::min(state.remaining, int(mpz_get_si(quotient.z)));
        for (int c = lower_digit; c <= upper_digit; c++) {
            State next;
            next.depth = state.depth + 1;
            next.remaining = state.remaining - c;
            next.zeros = state.zeros + (digit == 0);
            mpz_set(next.root.z, next_root.z);
            mpz_set(next.residual.z, z.z);
            mpz_submul_ui(next.residual.z, ten[next.depth].z, c);
            result.push_back(std::move(next));
        }
    }
    return result;
}
int main(int argc, char** argv) {
    if (argc != 6) {
        std::cerr << "usage: prefix_light digits cap max_zeros threads output.json\n";
        return 1;
    }
    target = std::stoi(argv[1]);
    int cap = std::stoi(argv[2]);
    zero_limit = std::stoi(argv[3]);
    int workers = std::stoi(argv[4]);
    if (target < 2 || cap < 0 || cap > 9 || zero_limit < 0 || zero_limit > 2 || workers < 1) return 1;
    ten.resize(2 * target + 1);
    for (int i = 0; i <= 2 * target; i++) mpz_ui_pow_ui(ten[i].z, 10, i);
    std::deque<State> shared;
    for (int digit = 1; digit <= 9; digit++) {
        for (int high = 0; high <= cap; high++) {
            if (digit * digit >= (high + 1) * 10 || (digit + 1) * (digit + 1) <= high * 10) continue;
            State state;
            state.depth = 1;
            state.remaining = cap - high;
            state.zeros = 0;
            mpz_set_ui(state.root.z, digit);
            mpz_set_si(state.residual.z, digit * digit - 10 * high);
            shared.push_back(std::move(state));
        }
    }
    std::mutex mutex;
    std::condition_variable condition;
    int active = 0;
    bool finished = false;
    std::vector<Statistics> statistics(workers);
    std::vector<std::thread> pool;
    auto beginning = std::chrono::steady_clock::now();
    for (int worker = 0; worker < workers; worker++) {
        pool.emplace_back([&, worker]() {
            auto& stats = statistics[worker];
            std::vector<State> pending;
            while (true) {
                if (pending.empty()) {
                    std::unique_lock<std::mutex> lock(mutex);
                    condition.wait(lock, [&]() { return finished || !shared.empty(); });
                    if (finished) return;
                    pending.push_back(std::move(shared.front()));
                    shared.pop_front();
                    active++;
                }
                for (int step = 0; step < 128 && !pending.empty(); step++) {
                    State state = std::move(pending.back());
                    pending.pop_back();
                    stats.visited++;
                    stats.maximum_depth = std::max(stats.maximum_depth, state.depth);
                    if (state.depth > deepest_depth.load()) {
                        Big high;
                        recover_high(high, state);
                        record_deepest(state.root.z, high.z, state.depth);
                    }
                    if (state.depth == target) {
                        Big high;
                        recover_high(high, state);
                        record_witness(state.root.z, high.z);
                    } else if (state.remaining == 0) {
                        close_zero_budget(state, stats);
                    } else {
                        for (auto& child : children(state)) pending.push_back(std::move(child));
                    }
                }
                {
                    std::lock_guard<std::mutex> lock(mutex);
                    if (pending.empty()) active--;
                    while (pending.size() > 1 && shared.size() < 10000) {
                        shared.push_back(std::move(pending.back()));
                        pending.pop_back();
                    }
                    if (shared.empty() && active == 0) finished = true;
                }
                condition.notify_all();
            }
        });
    }
    for (auto& thread : pool) thread.join();
    Statistics total;
    for (const auto& value : statistics) {
        total.visited += value.visited;
        total.zero_budget += value.zero_budget;
        total.interval_tests += value.interval_tests;
        total.maximum_depth = std::max(total.maximum_depth, value.maximum_depth);
    }
    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - beginning).count();
    std::ofstream out(argv[5]);
    out << "{\n  \"target_digits\": " << target
        << ",\n  \"digit_sum_cap\": " << cap
        << ",\n  \"maximum_zeros\": " << zero_limit
        << ",\n  \"threads\": " << workers
        << ",\n  \"maximum_surviving_depth\": " << total.maximum_depth
        << ",\n  \"target_survives\": " << (found.load() ? "true" : "false")
        << ",\n  \"explicit_states_visited\": " << total.visited
        << ",\n  \"zero_budget_branches\": " << total.zero_budget
        << ",\n  \"exact_interval_tests\": " << total.interval_tests
        << ",\n  \"elapsed_seconds\": " << elapsed;
    if (found.load()) out << ",\n  \"witness_root\": \"" << witness_root
        << "\",\n  \"witness_high\": \"" << witness_high << "\"";
    out << ",\n  \"deepest_root\": \"" << deepest_root
        << "\",\n  \"deepest_high\": \"" << deepest_high << "\"";
    out << "\n}\n";
    std::cout << "cap=" << cap << " target=" << target << " max=" << total.maximum_depth
              << " survives=" << found.load() << " states=" << total.visited
              << " seconds=" << elapsed << std::endl;
}
