"""Independent asymptotic word ODE and exact finite-d tensor moment checks.

A_k = P_k ... P_1, P_i = I-u_i u_i^T, u_i uniform on the real unit sphere.
Time is t=k/d. A means A_k and B means its transpose. No external I/O.

The exact tensor transition uses the sphere identity
 E[u_i1 ... u_i(2r)] = sum_pairings(delta products)/[d(d+2)...(d+2r-2)].
It acts linearly on products of traces of cyclic words. After dividing a state
containing j traces by d^j, this script verifies T_d=I+G/d+O(d^-2)
entry by entry. The finite-dimensional Euler limit is exp(tG), starting at 1.
This gives limits of expectations without assuming asymptotic freeness.

The independent word ODE selects nonempty subsets of the P insertion points;
a selection of r cuts contributes (-1)^r times the product of segment moments.
For pure words its generating series M obeys
 M_t = -z M_z/(1+M),  M(z,0)=z/(1-z).
Thus M=z(1+M)exp[-t/(1+M)], and Lagrange inversion gives
 m_s(t)=exp(-st)/s * sum_{j=0}^{s-1}(s-j)(st)^j/j!.
At t=1 this telescopes to s^s/(s! exp(s)).

For s=2, h(t)=E||A_k^2||_F^2/d tends to
 exp(-2t)+(t+t^2)exp(-3t), whereas m_2(t)=(1+t)exp(-2t).
At t=1 the positive gap is (e-2)/e^3.
For fixed s the normalized trace-word limits also hold in probability:
replacing one projection changes a degree-l normalized trace word by at most
2l/d (contractions, telescoping, and nuclear norm ||P-Q||_1 <= 2).
For D=[tr(A_d^2)-||A_d^2||_F^2]/d, bounded differences therefore gives
 P(D<0) <= exp[-d(E D)^2/72] once E D>0.

Scope: uniform sphere laws, not arbitrary isotropic laws. These are symbolic
and exact-rational computations, not Lean proofs. Monte Carlo is diagnostic.
"""
from __future__ import annotations

import argparse
import itertools
from functools import lru_cache
from collections import Counter, defaultdict

import sympy as sp
import mpmath as mp

t = sp.symbols("t", real=True)
d = sp.symbols("d", positive=True, integer=True)


def transpose_word(word):
    return word[::-1].translate(str.maketrans("AB", "BA"))


def canonical(word):
    """Cyclic trace invariance and trace(M)=trace(M^T)."""
    if not word:
        return ""
    dual = transpose_word(word)
    return min(w[i:] + w[:i] for w in (word, dual) for i in range(len(w)))


def cuts(word):
    """P insertions after letters, after collapsing P^2=P at a BA boundary."""
    n = len(word)
    return [i for i in range(n) if not (word[i] == "A" and word[(i+1) % n] == "B")]


def segments(word, selected):
    """The nonempty matrix segments between successive selected insertion points."""
    n = len(word)
    result = []
    for a, b in zip(selected, selected[1:] + selected[:1]):
        length = (b-a) % n or n
        result.append("".join(word[(a+j) % n] for j in range(1, length+1)))
    return result


@lru_cache(None)
def ode_moment(word):
    word = canonical(word)
    positions = cuts(word)
    forcing = sp.Integer(0)
    for r in range(2, len(positions)+1):
        for selected in itertools.combinations(positions, r):
            forcing += (-1)**r * sp.prod(ode_moment(canonical(s))
                                         for s in segments(word, list(selected)))
    forcing = sp.expand(forcing)
    lam = len(positions)
    u = sp.symbols("u", real=True)
    integral = sp.integrate(sp.expand(sp.exp(lam*t)*forcing), t)
    answer = sp.exp(-lam*t)*(1+integral-integral.subs(t, 0))
    answer = sp.expand(sp.simplify(answer))
    assert sp.simplify(sp.diff(answer, t)+lam*answer-forcing) == 0
    assert answer.subs(t, 0) == 1
    return answer


def pure_formula(n):
    return sp.exp(-n*t)*sum(sp.Rational(n-k, n)*(n*t)**k/sp.factorial(k)
                            for k in range(n))


@lru_cache(None)
def matchings(endpoints):
    if not endpoints:
        return ((),)
    first = endpoints[0]
    result = []
    for j in range(1, len(endpoints)):
        rest = endpoints[1:j]+endpoints[j+1:]
        for tail in matchings(rest):
            result.append(((first, endpoints[j]),)+tail)
    return tuple(result)


def wick_trace_words(forms, pairing):
    """Contract u endpoints; traverse each alternating pairing/matrix cycle."""
    paired = {}
    for a, b in pairing:
        paired[a] = b
        paired[b] = a
    unused = set(range(len(forms)))
    traces = []
    while unused:
        edge = min(unused)
        start = 2*edge
        point = start
        pieces = []
        while True:
            edge, direction = divmod(point, 2)
            unused.remove(edge)
            pieces.append(forms[edge] if direction == 0 else transpose_word(forms[edge]))
            point = paired[point ^ 1]
            if point == start:
                break
        traces.append(canonical("".join(pieces)))
    return tuple(sorted(traces))


@lru_cache(None)
def wick_counts(forms):
    return Counter(wick_trace_words(forms, pairing)
                   for pairing in matchings(tuple(range(2*len(forms)))))


def trace_expansion(word):
    result = [(1, (word,), ())]
    positions = cuts(word)
    for r in range(1, len(positions)+1):
        for selected in itertools.combinations(positions, r):
            result.append(((-1)**r, (), tuple(segments(word, list(selected)))))
    return result


@lru_cache(None)
def exact_transition(state):
    """E[prod tr(words(A_{k+1})) | A_k], from exact sphere Wick integrals."""
    result = defaultdict(lambda: sp.Integer(0))
    for choices in itertools.product(*(trace_expansion(w) for w in state)):
        sign = sp.prod(choice[0] for choice in choices)
        retained = tuple(w for choice in choices for w in choice[1])
        forms = tuple(w for choice in choices for w in choice[2])
        if not forms:
            result[tuple(sorted(map(canonical, retained)))] += sign
            continue
        denominator = sp.prod(d+2*j for j in range(len(forms)))
        for contracted, multiplicity in wick_counts(forms).items():
            target = tuple(sorted(tuple(map(canonical, retained))+contracted))
            result[target] += sign*multiplicity/denominator
    return {s: sp.factor(c) for s, c in result.items() if c != 0}


def closure(initial):
    states = {initial}
    pending = [initial]
    while pending:
        state = pending.pop()
        for target in exact_transition(state):
            if target not in states:
                states.add(target)
                pending.append(target)
    return sorted(states)


def exact_matrix(states):
    index = {state: i for i, state in enumerate(states)}
    matrix = sp.zeros(len(states))
    for i, state in enumerate(states):
        for target, coefficient in exact_transition(state).items():
            matrix[i, index[target]] = coefficient
    return matrix


def finite_trace_two(dimension, count):
    """Closed exact E tr(A_count^2), using the three degree-two tensor states."""
    a = 1-sp.Rational(2, dimension)
    alpha = sp.Rational(dimension**2-2, dimension*(dimension+2))
    q = 1-sp.Rational(1, dimension)
    return ((dimension**2+dimension-2)*alpha**count
            -(dimension**2-dimension)*a**count+2*q**count)/2


def verify_trace_two():
    states = closure(("AA",))
    matrix = exact_matrix(states)
    row = states.index(("AA",))
    for dimension in range(2, 8):
        update = matrix.subs(d, dimension)
        values = sp.Matrix([dimension**len(state) for state in states])
        for count in range(8):
            assert values[row] == finite_trace_two(dimension, count)
            values = update*values
    print("closed finite-d trace-square formula verified exactly at 48 (d,k) pairs")


def verify_exact(n=2):
    initial = (canonical("A"*n+"B"*n),)
    states = closure(initial)
    matrix = exact_matrix(states)
    print("exact tensor closure for frobenius power", n, "has", len(states), "states")
    initial_values = sp.Matrix([d**len(state) for state in states])
    # One projection is idempotent: every trace word equals d-1 after the first step.
    assert all(sp.factor(value-(d-1)**len(state)) == 0
               for state, value in zip(states, matrix*initial_values))
    # Its leading normalized generator reproduces the independently derived word ODE.
    generator = sp.zeros(len(states))
    for i, state in enumerate(states):
        for j, target in enumerate(states):
            normalized = matrix[i, j]*d**(len(target)-len(state))
            generator[i, j] = sp.limit(d*(normalized-int(i == j)), d, sp.oo)
            remainder = sp.limit(d**2*(normalized-int(i == j)-generator[i,j]/d), d, sp.oo)
            assert remainder.is_finite is True
    limit_vector = sp.Matrix([sp.prod(ode_moment(w) for w in state) for state in states])
    residual = limit_vector.diff(t)-generator*limit_vector
    assert all(sp.simplify(x) == 0 for x in residual)
    print("exact normalized T_d=I+G/d+O(d^-2); generator matches word ODE for every state")
    row = states.index(initial)
    mp.mp.dps = 60
    for dimension in (3, 10, 30, 100, 300, 1000, 3000):
        numerical = mp.matrix([[mp.mpf(str(matrix[i, j].subs(d, dimension).evalf(65)))
                                for j in range(len(states))] for i in range(len(states))])
        values = mp.matrix([mp.mpf(dimension)**len(state) for state in states])
        values = numerical**dimension * values
        print("d=%4d  E||A^%d||F^2/d=%s" % (dimension, n, mp.nstr(values[row]/dimension, 18)))
    return states, matrix


def monte_carlo(states, matrix, power):
    """Independent direct matrix simulation; it does not use the word expansion."""
    import numpy as np
    rng = np.random.default_rng(485413)
    row = states.index((canonical("A"*power+"B"*power),))
    for dimension, repeats in ((3, 4000), (10, 3000), (30, 1500)):
        samples = np.empty((repeats, 2))
        for trial in range(repeats):
            a = np.eye(dimension)
            for _ in range(dimension):
                u = rng.standard_normal(dimension)
                u /= np.linalg.norm(u)
                a -= np.outer(u, u @ a)
            ap = np.linalg.matrix_power(a, power)
            samples[trial] = np.trace(ap)/dimension, np.sum(ap*ap)/dimension
        update = mp.matrix([[mp.mpf(str(matrix[i, j].subs(d, dimension).evalf(65)))
                             for j in range(len(states))] for i in range(len(states))])
        values = update**dimension * mp.matrix([mp.mpf(dimension)**len(state) for state in states])
        mean = samples.mean(axis=0)
        se = samples.std(axis=0, ddof=1)/np.sqrt(repeats)
        print("Monte Carlo d=%d n=%d: trace %.12f +/- %.3g; fro %.12f +/- %.3g; exact fro %s" %
              (dimension, repeats, mean[0], se[0], mean[1], se[1], mp.nstr(values[row]/dimension, 14)))
        if power == 2:
            print("  exact trace", sp.N(finite_trace_two(dimension, dimension)/dimension, 15))
        # A diagnostic, not a mathematical certificate or acceptance test.
        print("  fro discrepancy in standard errors", float((mean[1]-float(values[row]/dimension))/se[1]))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-power", type=int, default=4)
    parser.add_argument("--tensor-power", type=int, default=2)
    parser.add_argument("--monte-carlo", action="store_true")
    args = parser.parse_args()
    for n in range(1, args.max_power+1):
        pure = ode_moment("A"*n)
        assert sp.simplify(pure-pure_formula(n)) == 0
        fro = ode_moment(canonical("A"*n+"B"*n))
        at_one = sp.simplify(fro.subs(t, 1))
        trace_one = sp.exp(-n)*sp.Rational(n**n, sp.factorial(n))
        print("s=", n, "trace(t)=", pure)
        print("s=", n, "frobenius(t)=", fro)
        print("at t=1: trace=", trace_one, "frobenius=", at_one,
              "gap=", sp.N(trace_one-at_one, 18))
    verify_trace_two()
    states, matrix = verify_exact(args.tensor_power)
    if args.monte_carlo:
        monte_carlo(states, matrix, args.tensor_power)


if __name__ == "__main__":
    main()
