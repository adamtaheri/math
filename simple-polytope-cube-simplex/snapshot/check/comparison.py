"""Check the three numerical examples in section 7 by exact arithmetic.

Run from the repository root with Python 3.10 or later. No extra packages.
The comparisons use sufficient conditions, not actual optimal dimensions.
"""
from fractions import Fraction
from math import comb, prod


def earlier(ell, k, d, strengthen=True):
    """De Loera et al., Definition 2.4, Theorem 2.7 and Remark 2.10."""
    if d < max(ell, 2 * k):
        return False
    a, r = divmod(d, ell - 1)
    m = a * comb(ell - 1, 2) + comb(r, 2)
    alpha = Fraction(comb(k, 2) * m, 3 * comb(d, 2))

    def central(i):
        return comb(d // 2, i) + comb((d + 1) // 2, i)

    def upper(i):
        return Fraction(comb(d - i, k - i) * central(i), central(k))

    if k == 4 and strengthen:
        alpha /= 2
    return upper(k - 1) + alpha * upper(0) < 2 * k + 1


def product_test(ell, k, d):
    """Equation (7) in the manuscript, with denominators cleared."""
    return d >= 2 * k - 1 and (
        4 * prod(d + j * (ell - 3) for j in range(k))
        < 5 * prod(d - 2 * j for j in range(k))
    )


def first(test, ell, k, stop):
    return next(d for d in range(1, stop + 1) if test(ell, k, d))


if __name__ == "__main__":
    print("ell k   Thm2.7   with-Rmk2.10   5B   Eq7")
    cases = [(3, 3, 25, 25, 30, 29), (3, 4, 63, 47, 60, 57),
             (3, 5, 157, 157, 100, 93)]
    for ell, k, *expected in cases:
        unstrengthened = lambda l, r, d: earlier(l, r, d, strengthen=False)
        actual = [first(unstrengthened, ell, k, 200), first(earlier, ell, k, 200),
                  5 * (ell - 1) * comb(k, 2), first(product_test, ell, k, 200)]
        if actual != expected:
            raise ValueError((ell, k, actual, expected))
        print(ell, k, *actual, sep="    ")
