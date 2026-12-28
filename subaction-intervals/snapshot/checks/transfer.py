"""Independent finite-range diagnostics for §§2–5 and 7. Python 3.9+, mpmath 1.3.0.

These are high-precision comparisons for truncated potentials. Only the final
rational bound is exact. No truncation result is used in the proof.
"""
from fractions import Fraction as F
from itertools import product
from mpmath import mp

mp.dps = 100
K = 4  # retain surcharges only for marker distances 1,...,K


def surcharge(k, s, i, j, n):
    # Marker types start at 1. Type 0 means a zero.
    if k == 2:  # first four distances of §5 with T_1=4096
        if i == j == 2:
            return mp.mpf(([1, 3, 3, 3], [2] * 4)[s][n - 1]) / 4096
        return 0
    if k == 4:
        if i == j == 3 and s == 1:
            return mp.mpf(2) ** -n
        if max(i, j) > 2:
            return 0
        s = int((s == 0 and i == j == 2) or (s == 1 and i == 1 and j == 2))
    return mp.mpf("0.5") * (s == 0 and n == 1) + mp.mpf("0.125") * (s == 1 and n in (3, 4))


def verify(costs, M, beta):
    beta = mp.mpf(beta)
    k = len(costs)
    eta = mp.exp(-M * beta)
    cost = [0] + costs
    letters = list(product(range(2), range(k + 1)))
    blank = [(s, 0, 0) for s in range(2)]
    states = blank + list(product(range(2), range(1, k + 1), range(K)))
    L = mp.zeros(len(states))
    # State of a tail = initial phase, first marker in the run and its offset.
    # If offset >= K or no such marker occurs, use blank. Prepend one letter.
    for r, (s, j, d) in enumerate(states):
        for t, i in letters:
            price = cost[i] + M * (t != s)
            if i and j and t == s:
                price += surcharge(k, s, i, j, d + 1)
            if i:
                pre = (t, i, 0)
            elif t == s and j and d + 1 < K:
                pre = (t, j, d + 1)
            else:
                pre = blank[t]
            L[r, states.index(pre)] += mp.exp(-beta * price)

    # Left and right Perron vectors of the finite transfer matrix.
    spectrum, left, right = mp.eig(L, left=True, right=True)
    r = max(range(len(spectrum)), key=lambda j: abs(spectrum[j]))
    P = mp.log(mp.re(spectrum[r]))
    h = [mp.re(right[j, r] / right[0, r]) for j in range(len(states))]
    nu = [mp.re(left[r, j] / left[r, 0]) for j in range(len(states))]
    assert min(h + nu) > 0
    dual, mass = [], []
    for s in range(2):
        idx = [j for j, u in enumerate(states) if u[0] == s]
        dual.append(sum(nu[j] for j in idx))
        mass.append(sum(nu[j] * h[j] for j in idx))
        for j in idx:
            assert mp.exp(-K * P) - mp.mpf('1e-65') <= h[j] / h[s] <= 1 + mp.mpf('1e-65')

    # The renewal route has no tail states.
    t = mp.matrix([mp.exp(-beta * b / 2) for b in costs])
    T = mp.diag(t)

    def D(s, p):
        def gap(i, j):
            return sum(mp.expm1(-beta * surcharge(k, s, i, j, n)) * mp.exp(-p * n)
                       for n in range(1, K + 1))
        R = mp.matrix([[gap(i, j) for j in range(1, k + 1)] for i in range(1, k + 1)])
        G = (t.T * mp.inverse(mp.eye(k) - T * R * T) * t)[0]
        return mp.exp(p) / (1 + G) - 1

    d0, d1 = [D(s, P) for s in range(2)]
    g0, g1 = [mp.diff(lambda p: D(s, p), P) for s in range(2)]
    tests = [(d0 * d1, eta ** 2),
             (dual[0] / dual[1], d1 / eta),
             (mass[0] / mass[1], g0 * d1 / (g1 * d0)),
             (h[0] / h[1], (1 + d0) * d1 / ((1 + d1) * eta))]
    assert all(abs(a / b - 1) < mp.mpf("1e-55") for a, b in tests)
    print(len(letters), "letters,", len(states), "states, beta =", beta,
          "pressure =", mp.nstr(P, 15), "four relative errors below 1e-55")


def crossing_bound():
    # Four-symbol table of §4, j>=3, beta = L_j log(3/2) or L_j log(5/2).
    # At p1<=exp(-beta), the discount error is <=4 beta exp(-beta)<=8/beta.
    # beta>2 L_j/5, L_j>=32768. Earlier errors <=2j (2/3)^(2^(2^j))
    # and this decreases in j. Later errors <=4 L_j/L_(j+1)<=4/65536.
    error = F(8 * 5, 2 * 32768) + 6 * F(2, 3)**256 + F(4, 65536)
    assert error < F(1, 1000)
    assert 1 - 2 * F(2, 3) + error < 0 < 1 - 2 * F(2, 5) - error
    print("Four-symbol rational error majorant < 1/1000 at both test scales for j >= 3")


if __name__ == "__main__":
    verify([1], 5, "7.5")
    verify([1, 2], 6, "4.5")
    verify([1, 1, 3, 1], 7, "2.25")
    crossing_bound()
