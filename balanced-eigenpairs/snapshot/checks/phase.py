"""Exact full-alphabet tests for the sharpness example in Section 8.

Set beta = k log(2). Integer A and t make every uncentered weight
rational. The centered operator divided by sqrt(a*b) has the same
entries as the uncentered one. No logarithmic limits are tested here.
"""
from fractions import Fraction as F
from itertools import product


def check(p, A, t, k):
    symbols = range(p + 1)
    # Rows identify the current symbol, columns the prepended symbol.
    raw = [[F(1, 2**(k * A * (bool(i) != bool(j)))) for j in symbols]
           for i in symbols]
    score = [F(1, 2**(k * t * bool(i))) for i in symbols]
    h = [sum(w*s for w, s in zip(row, score)) for row in raw]
    scale = [x/y for x, y in zip(h, score)]
    M = [[w/d for w, d in zip(row, scale)] for row in raw]
    q, r = F(1, 2**(k*A)), F(1, 2**(k*t))
    a, b = 1 + p*q*r, p + q/r
    assert scale == [a] + [b]*p
    assert h == [a] + [b*r]*p
    assert (b > p*a) == (p*r < 1)
    assert (b == p*a) == (p*r == 1)
    assert all(sum(M[i][j]*h[j] for j in symbols) == h[i] for i in symbols)

    # Solve for the one-symbol dual masses by an exact linear system.
    # Keep the first p equations of (M transposed - Id) w = 0, then normalize.
    aug = [[M[i][j] - (i == j) for i in symbols] + [F(0)] for j in range(p)]
    aug.append([F(1)]*(p+2))
    for k0 in symbols:
        pivot = next(i for i in range(k0, p+1) if aug[i][k0])
        aug[k0], aug[pivot] = aug[pivot], aug[k0]
        aug[k0] = [x / aug[k0][k0] for x in aug[k0]]
        for i in symbols:
            if i != k0:
                aug[i] = [x - aug[i][k0]*y for x, y in zip(aug[i], aug[k0])]
    nu = [row[-1] for row in aug]
    assert sum(nu) == 1 and min(nu) > 0
    assert all(sum(M[i][j]*nu[i] for i in symbols) == nu[j] for j in symbols)
    mu = [x*y for x, y in zip(h, nu)]  # common normalization cancels
    assert sum(nu[1:])/nu[0] == p*r
    assert sum(mu[1:])/mu[0] == p*r*r*b/a
    # The normalized preimage transitions preserve the equilibrium law.
    P = [[M[i][j]*h[j]/h[i] for j in symbols] for i in symbols]
    assert all(sum(row) == 1 for row in P)
    assert all(sum(P[i][j]*mu[i] for i in symbols) == mu[j] for j in symbols)


if __name__ == '__main__':
    count = 0
    for p, A, k in product((2, 3, 4, 7), range(2, 7), (1, 2, 3, 8)):
        for t in range(1, A):
            check(p, A, t, k)
            count += 1
    print("Verified exact full-alphabet eigenvectors and phase mass ratios for",
          count, "systems")
