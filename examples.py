"""Finite regression tests for the paper. Python 3.10+, standard library only.

These are checks of exact arithmetic, not numerical evidence about asymptotic thresholds.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, gcd, prod


def require(b, args):
    if not b:
        raise ArithmeticError(args)


def primes(k):
    return [p for p in range(2, k+1) if all(p % q for q in range(2, p))]


def digit_test(m, k, p):
    while k:
        if m % p + k % p >= p:
            return False
        m, k = m//p, k//p
    return True


def first_values():
    known = (6, 7, 7, 23, 62, 143, 44, 159, 46, 47, 174, 2239, 239, 719, 241)
    for k, want in enumerate(known, 2):
        ps = primes(k)
        first = next(n for n in range(k+2, want+1)
                     if all(digit_test(n-k, k, p) for p in ps))
        require(first == want, (k, first, want))
        other = next(n for n in range(k+2, want+1) if gcd(comb(n, k), factorial(k)) == 1)
        require(first == other, (k, first, other))
    print("Minimum g(k), k = 2 through 16:", known)


def progression_tests():
    # Direct integer binomial coefficients check both carry tests, even
    # when the index progression is not a unit modulo the prime.
    count = 0
    positive = [0, 0, 0]
    for p in [2, 3, 5, 7, 11]:
        ks = range(1, p*p) if p <= 5 else sorted({1, p-1, p, p+1, 2*p-1, p*p-2, p*p-1})
        for x, y in product(ks, repeat=2):
            left = p - max(x % p, y % p)
            right = p - max(x//p, y//p)
            for d, a in product((1, p-1, p, 2*p, p*p, p*p+1), (0, 1, p-1, p, p*p-1)):
                v = 0 if d % p else (1 if d % (p*p) else 2)
                good = 0
                for j in range(p*p):
                    m = a + d*j
                    actual = (comb(m+x, x)*comb(m+y, y)) % p != 0
                    predicted = m % p < left and (m//p) % p < right
                    require(actual == predicted, (p, x, y, a, d, j))
                    good += actual
                    count += 1
                if good:
                    positive[v] += 1
                    require(good == [left*right, p*right, p*p][v], (p, x, y, a, d, good))
    print("Two-digit comparisons:", count, "positive local counts by step type:", positive)


def full_periods():
    count = 0
    for k in range(2, 8):
        ps = primes(k)
        powers = []
        for p in ps:
            pe = p
            while pe <= k:
                pe *= p
            powers.append(pe)
        period = prod(powers)
        for ks, a, d in product(((k,), (1, k), (k-1, k)), (0, 1, k), (1, 2, 4, 6, 9)):
            def ok(j, p):
                return all(comb(a+d*j+x, x) % p for x in ks)
            expected = prod(sum(ok(j, p) for j in range(pe)) for p, pe in zip(ps, powers))
            actual = sum(gcd(prod(comb(a+d*j+x, x) for x in ks), factorial(k)) == 1
                         for j in range(period))
            require(expected == actual, (k, a, d, ks))
            count += 1
    print("Full-period CRT comparisons:", count)


def signed_weights():
    # Exact rational checks of the signed expansion in Lemma 5.
    tests = negative = 0
    for p in (5, 7, 11, 13):
        for length in range(3, p+1):
            for width in range(2, length):
                for a in range(p):
                    inner = {(a+i) % p for i in range(length-width+1)}
                    allowed = {(a+i) % p for i in range(length)}
                    smooth = [F(sum((x-h) % p in inner for h in range(width)), width)
                              for x in range(p)]
                    require(all(0 <= t <= int(x in allowed) for x, t in enumerate(smooth)), (p, a))
                    mean = sum(smooth, F(0))/p
                    require(mean == F(length-width+1, p), (p, length, width))
                    for bad in (set(), {a}, {x for x in range(p*p) if x//p == p-1}):
                        f = [int(x % p in allowed and x not in bad) for x in range(p*p)]
                        r = [F(t)-smooth[x % p] for x, t in enumerate(f)]
                        q = sum(map(abs, r), F(0))/(p*p)
                        neg = sum((max(0, -t) for t in r), F(0))/(p*p)
                        negative += neg > 0
                        mu = F(sum(f), p*p)
                        require(mean + q == mu + 2*neg <= mu + F(2*len(bad), p*p),
                                (p, a, length, width))
                        tests += 1
    print("Signed expansion comparisons:", tests, "including negative parts:", negative)


if __name__ == "__main__":
    first_values()
    progression_tests()
    full_periods()
    signed_weights()
