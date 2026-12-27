#!/usr/bin/env python3
"""Finite examples for the carpooling inequalities."""
import random
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, exp, log, log2

def say(tag, *a): print(f"[{tag}]", *a, flush=True)

# ---------- slopes d_s and costs f(s) from (1) ----------
def table(eta, size):
    d = [0 * eta, eta]
    cap = Q(1) if isinstance(eta, Q) else 1.0
    while len(d) <= size: d.append(d[-1] + min(d[-1], cap) / 64)
    f = [0 * eta]
    for s in range(1, len(d)): f.append(f[-1] + d[s])
    return d, f

def upper(t):
    """A rational upper bound for exp(t)-1: 2t for 0<=t<=1 and -min(1,-t)/2 for t<=0."""
    assert t <= 1
    return 2 * t if t >= 0 else max(Q(-1), t) / 2

def greedy(x, i, j, first=True):
    """One step. In a tie the first or the second person goes up."""
    y = list(x)
    up, down = (i, j) if x[i] < x[j] or (x[i] == x[j] and first) else (j, i)
    y[up] += 1; y[down] -= 1
    return tuple(y)

def third(f, x, y, z):
    """Change of the two costs to a third point z when x and y are drawn."""
    x, y = min(x, y), max(x, y)
    return f[abs(x+1-z)] + f[abs(y-1-z)] - f[abs(x-z)] - f[abs(y-z)]

def check_triples():
    count = 0
    assert isinstance(upper(Q(-2)), Q) and upper(Q(-2)) == Q(-1, 2)
    for eta in (Q(1, 8), Q(1, 96), Q(1, 256)):
        d, f = table(eta, 420)
        assert all(isinstance(t, Q) for t in d + f)
        assert d[-1] > 1                       # the slopes reach their linear part
        for s in range(401):
            for j in range(s + 1):
                v = third(f, 0, j, s), third(f, 0, s, j), third(f, j, s, 0)
                excess = sum(map(upper, v))
                bound = 12 * eta - min(d[s], Q(1)) / 8
                assert isinstance(excess, Q) and isinstance(bound, Q)
                assert excess <= bound
                count += 1
    say("inequality (5)", f"{count} triples of positions, in exact fractions: ok")

def check_drift():
    states = 0
    for n in range(3, 8):
        eta = Q(1, 128); d, f = table(eta, 24)
        for x in combinations_with_replacement(range(-6, 7), n):
            if sum(x): continue
            P = list(combinations(range(n), 2))
            total = Q()
            for i, j in P:
                y = greedy(x, i, j)
                own = f[abs(y[i]-y[j])] - f[abs(x[i]-x[j])]
                rest = [third(f, x[i], x[j], x[k]) for k in range(n) if k not in (i, j)]
                change = sum(f[abs(y[a]-y[b])] - f[abs(x[a]-x[b])] for a, b in P)
                assert change == own + sum(rest) and change <= n          # Psi grows by at most 1
                assert x[i] == x[j] or change <= 0                        # and only in a tie
                total += 2 * upper(own / 2) + sum(map(upper, rest))
            slopes = sum(min(d[abs(x[i]-x[j])], 1) for i, j in P)
            assert isinstance(total, Q) and isinstance(slopes, Q)
            assert total / (n * len(P)) <= 6 * eta - slopes / (24 * n * n)
            states += 1
    say("Lemma 2", f"all {states} balance vectors with 3 to 7 people and entries up to 6: ok")

def check_far():
    """Random large states: Lemma 2 itself, inequality (7), and f(s) <= 4R^2 min(d_s,1) for s <= 2R."""
    rng = random.Random(1); states = 0
    for R in (2, 3, 5, 9):
        eta = float(R) ** -64; d, f = table(eta, 16000)
        assert all(f[s] <= 4*R*R*min(d[s], 1) for s in range(2*R + 1))
        K = 1 + next(k for k in range(10**6) if (65/64) ** k >= 1/eta)
        assert d[K] >= 1 and all(f[s] >= (s-K)**2/128 for s in range(K, 16001))
        for n in (6, 9, 13):
            for _ in range(25):
                w = rng.choice((1, 3, 40, 1000, 7000))
                x = [rng.randint(-w, w) for _ in range(n)]
                while sum(x):
                    i = rng.randrange(n); x[i] += 1 if sum(x) < 0 else -1
                if max(x) - min(x) > 15900: continue
                P = list(combinations(range(n), 2))
                psi = lambda y: sum(f[abs(y[a]-y[b])] for a, b in P) / n
                p = psi(x)
                assert sum(max(abs(v)-K, 0)**2 for v in x) <= 256*p*(1+1e-9) + 1e-9
                mean = sum(exp(psi(greedy(x, i, j)) - p) - 1 for i, j in P) / len(P)
                right = 6*eta - sum(min(d[abs(x[i]-x[j])], 1) for i, j in P) / (24*n*n)
                assert mean <= right + 1e-10
                states += 1
    say("Lemma 2 and (7)", f"{states} random balance vectors with entries up to 7000, floating point: ok")

# ---------- the energies S_j and F ----------
def check_energies():
    count = 0
    for n in range(3, 8):
        for x in combinations_with_replacement(range(-5, 6), n):
            if sum(x): continue
            h = [abs(v) for v in x]
            for b in range(1, 5):
                S = lambda y: sum(max(abs(v)-b, 0) for v in y)
                F = lambda y: sum(max(abs(v)-b, 0)**2 for v in y)
                for i, j in combinations(range(n), 2):
                    y = greedy(x, i, j); a, c = S(y) - S(x), F(y) - F(x)
                    assert a <= 1 and c <= 2
                    if a > 0 or c > 0: assert x[i] == x[j] and h[i] >= b
                    if max(h[i], h[j]) > b > min(h[i], h[j]): assert a <= -1 and c <= -1
                    count += 1
    say("Sections 4 and 5", f"rules for S_j and F in {count} moves: ok")

def topsums(x):
    s = [0]
    for v in sorted(x, reverse=True): s.append(s[-1] + v)
    return s

def check_records():
    """Lemma 4 along trajectories with many ties, for both signs, and greedy stays below n."""
    rng = random.Random(3); cases = top = 0
    # The real threshold b can make u nonintegral, even when R is integral.
    for u4 in range(8, 401):
        u = Q(u4, 4)
        k = u // 2
        assert u/4 <= k <= u/2 and k*(u-k+1)**2 >= u**3/32
    for _ in range(250):
        n = rng.randint(4, 24); x = (0,)*n; M = topsums(x); N = topsums(x); D = 0
        E = [0] * 12; p = rng.choice((1, .9, .5))
        for _ in range(600):
            i, j = rng.sample(range(n), 2)
            if rng.random() < p:
                groups = {}
                for q, v in enumerate(x): groups.setdefault(v, []).append(q)
                ties = [v for v in groups if len(groups[v]) > 1]
                if ties:
                    v = max(ties) if rng.random() < .7 else rng.choice(ties)
                    i, j = rng.sample(groups[v], 2)
            x = greedy(x, i, j, rng.random() < .5)
            M = list(map(max, M, topsums(x))); N = list(map(max, N, topsums([-v for v in x])))
            for b in range(12): E[b] = max(E[b], sum(max(abs(v)-b, 0)**2 for v in x))
            h = max(map(abs, x))
            if h > D:
                D = h; assert D <= n - 1
                rec = M if max(x) == h else N
                for k in range(1, min(n, D) + 1): assert rec[k] >= k * (D-k+1)
                for b in range(min(12, D-1)):
                    assert 32 * E[b] >= (D-b)**3; cases += 1
        top = max(top, D)
    say("Lemma 4", f"record sums and energy at {cases} new heights, highest {top}: ok")

def check_paths():
    """The least possible peak of the energy over ALL greedy histories leading to a state."""
    cases = 0
    for n in range(3, 9):
        for b in (0, 1, 2):
            best = {(0,)*n: 0}; work = [(0,)*n]
            while work:
                new = []
                for x in work:
                    e = best[x]
                    for i, j in combinations(range(n), 2):
                        y = tuple(sorted(greedy(x, i, j)))
                        g = max(e, sum(max(abs(v)-b, 0)**2 for v in y))
                        if g < best.get(y, 10**9): best[y] = g; new.append(y)
                work = new
            for x, e in best.items():
                u = max(map(abs, x)) - b
                if u >= 2: assert 32 * e >= u**3; cases += 1
    say("Lemma 4", f"least energy over every history, {cases} states with 3 to 8 people: ok")

# ---------- the lower bound ----------
def check_forcing():
    """Section 6: requesting two equal people of a pool forces height r+1 within B steps,
    whatever the answers are. Tested against four kinds of answers."""
    rng = random.Random(4); runs = 0
    for r in range(1, 9):
        B = (r+1)*r*r + 1
        assert 2*B <= 6*r**3
        for rule in range(4):
            for _ in range(20):
                x = [0]*(2*r + 2)
                # start anywhere in the box
                for q in range(len(x)): x[q] = rng.randint(-r, r) if rng.random() < .5 else 0
                steps = 0
                while max(map(abs, x)) <= r:
                    seen = {}
                    for q, v in enumerate(x):
                        if v in seen: break
                        seen[v] = q
                    i, j = seen[v], q
                    up = (i, j, rng.choice((i, j)), i if steps % 2 else j)[rule]
                    x[up] += 1; x[i + j - up] -= 1; steps += 1
                assert steps <= B; runs += 1
    say("Section 6", f"forcing within B steps, {runs} runs up to r=8: ok")

def check_phases():
    """Section 6: the constants of the phase argument, for log n = 2^(2k)."""
    # Isolated draw indices, conditional mean and the effect of replacing one draw.
    from itertools import product
    n, length = 5, 3
    pairs = list(combinations(range(n), 2))
    def isolated(draws):
        counts = Counter(i for edge in draws for i in edge)
        return sum(j < 4 and counts[i] == counts[j] == 1 for i, j in draws)
    values = {draws: isolated(draws) for draws in product(pairs, repeat=length)}
    assert Q(sum(values.values()), len(values)) == (
        length * Q(comb(4, 2), comb(n, 2)) * Q(comb(n-2, 2), comb(n, 2))**(length-1))
    for draws, x in values.items():
        for pair in pairs:  # index zero suffices by symmetry of the draw positions
            assert abs(x - values[(pair,) + draws[1:]]) <= 3
    for k in range(6, 40):
        L = 2.0 ** (2*k)                                    # log n
        assert (2**k - 1) * log(16*k) <= L / 10             # a_k >= n^(-1/10) n
    n = 10**6
    for k in (6, 10, 50):
        l = n // k
        assert l >= n/(2*k) and (l-1)*log(1-4/n) >= log(1/2)
    say("Section 6", "constants of the phases, k from 6 to 39: ok")

# ---------- the process itself, small ----------
def check_process():
    for n, T in ((4, 10), (6, 20)):
        dp = Counter({((0,)*n, 0): 1})
        for _ in range(T):
            nxt = Counter()
            for (x, top), c in dp.items():
                for i, j in combinations(range(n), 2):
                    y = tuple(sorted(greedy(x, i, j)))
                    nxt[y, max(top, -y[0], y[-1])] += c
            dp = nxt
        assert sum(dp.values()) == comb(n, 2)**T
        law = Counter()
        for (x, top), c in dp.items(): law[top] += c
        mean = sum(t*c for t, c in law.items()) / comb(n, 2)**T
        say("example", f"greedy, n={n}, T={T}, all {comb(n,2)}^{T} inputs: mean D = {mean:.4f}")
    rng = random.Random(5)
    for n in (100, 10000):
        x = [0]*n; g = [0]*n; D = G = 0
        for _ in range(200000):
            i = rng.randrange(n); j = rng.randrange(n-1); j += j >= i
            if x[i] > x[j]: i, j = j, i
            x[i] += 1; x[j] -= 1; D = max(D, x[i], -x[j])
            if rng.random() < .5: i, j = j, i
            g[i] += 1; g[j] -= 1; G = max(G, abs(g[i]), abs(g[j]))
        say("example", f"one run, n={n}, T=200000: greedy {D}, coin flips {G}")

def check_constants():
    """The factors 1600/eps+2 and 1/7 of the paper imply the factors of Theorem 1."""
    assert 1000 * 4**(1/3) < 1600
    for k in range(1, 101):
        assert 1600/(k/100) + 2 <= 12800/(k/100) + 9
    assert Q(12800) + 9 == 12809 and Q(1, 3)**3 <= Q(1, 16)
    assert 1/(2*log(2)) > 0.7 and Q(1, 2) * min(Q(1, 2), Q(1, 3)) == Q(1, 6) and 128 > 7
    say("Theorem 1", "the constants fit together: ok")

def show_size():
    """One sufficient level-fit test at T = n and epsilon = 1."""
    for y in range(3, 400):                                 # y = log log n
        R = 1000 * (y + 4**(1/3))
        K = 2 + 64*log(R)/log(65/64)
        steps = log2(exp(1)) * y + 2                        # at least log2 log2 n + 1
        if K + 1 + steps <= (R-1)/2: break
    say("size", f"first integer log log n passing the level-fit test = {y} (T = n, epsilon = 1)")

if __name__ == "__main__":
    check_triples(); check_drift(); check_far(); check_energies(); check_records()
    check_paths(); check_forcing(); check_phases(); check_process()
    check_constants(); show_size()
    print("All checks passed.")
