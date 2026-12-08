#!/usr/bin/env python3
"""Checks for the note on ab+ac+ad+bc+bd+cd = n.  Python standard library only.

  python3 checks/six_products.py         four-variable identities through 1500, the residue cover,
                                         and the five-square identity through 200
  python3 checks/six_products.py 3000    the published four-variable checks through 3000
"""
import sys
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import factorial, gcd, isqrt, sqrt, pi


def chi(d):
    return (0, 1, -1)[d % 3]


def divisors(n):
    small = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return small + [n // d for d in reversed(small) if d * d != n]


def main_term(n):
    """M(n) = (1/2) sum_{d | n} d (3 chi(n/d) - chi(d))."""
    twice = sum(d * (3 * chi(n // d) - chi(d)) for d in divisors(n))
    assert twice % 2 == 0
    return twice // 2


def main_term_product(n):
    nu, m = 0, n
    while m % 3 == 0:
        nu, m = nu + 1, m // 3
    value = Fraction(3 ** (nu + 1) - chi(m), 2) * sum(Fraction(chi(d) * m, d) for d in divisors(m))
    assert value.denominator == 1
    return int(value)


def hurwitz(D):
    """Hurwitz class number H(D): reduced forms [A,B,C] of discriminant -D, weights 1/2 and 1/3."""
    total = Fraction(0)
    A = 1
    while 3 * A * A <= D:
        for B in range(-A + 1, A + 1):
            if (B * B + D) % (4 * A):
                continue
            C = (B * B + D) // (4 * A)
            if C < A or (C == A and B < 0):
                continue
            if B == 0 and A == C:
                total += Fraction(1, 2)
            elif A == B == C:
                total += Fraction(1, 3)
            else:
                total += 1
        A += 1
    return total


def counts(N):
    """r(n), t(n) for n <= N by direct enumeration."""
    r = [0] * (N + 1)
    t = [0] * (N + 1)
    for a in range(1, N + 1):
        for b in range(1, N + 1):
            if a * b + a + b > N:
                break
            for c in range(1, N + 1):
                e = a * b + a * c + b * c
                if e > N:
                    break
                t[e] += 1
                s = a + b + c
                for n in range(e + s, N + 1, s):
                    r[n] += 1
    return r, t


def nonnegative_counts(N):
    """Enumerate ordered nonnegative solutions, sorting first and restoring multiplicities."""
    result = [0] * (N + 1)
    for a in range(isqrt(N // 6) + 1):
        for b in range(a, isqrt(N // 3) + 1):
            if 3 * b * (a + b) > N:
                break
            for c in range(max(b, 1), isqrt(N) + 1):
                step = a + b + c
                first = a * b + (a + b) * c + step * c
                if first > N:
                    break
                orders = 24
                for multiplicity in Counter((a, b, c)).values():
                    orders //= factorial(multiplicity)
                # For d=c there is one more repeated entry. For d>c all orders count.
                result[first] += orders // (2 + (a == c) + (b == c))
                for n in range(first + step, N + 1, step):
                    result[n] += orders
    return result


def represented(N):
    """Sieve: which n <= N are ab+ac+ad+bc+bd+cd with a <= b <= c <= d positive."""
    hit = bytearray(N + 1)
    for a in range(1, N + 1):
        if 6 * a * a > N:
            break
        for b in range(a, N + 1):
            if a * b + (a + b) * b + (a + 2 * b) * b > N:
                break
            for c in range(b, N + 1):
                s = a + b + c
                first = a * b + (a + b) * c + s * c
                if first > N:
                    break
                hit[first::s] = b"\x01" * len(range(first, N + 1, s))
    return hit


def represented_small(N, amax=3, bmax=120):
    """The same sieve with a <= amax and b <= bmax only.  A hit still proves that n is represented."""
    hit = bytearray(N + 1)
    for a in range(1, amax + 1):
        for b in range(a, bmax + 1):
            for c in range(b, N + 1):
                s = a + b + c
                first = a * b + (a + b) * c + s * c
                if first > N:
                    break
                hit[first::s] = b"\x01" * len(range(first, N + 1, s))
    return hit


# ---------------------------------------------------------------- more than four variables

def pairs(x):
    """Sum of the pairwise products."""
    s = sum(x)
    twice = s * s - sum(t * t for t in x)
    return twice // 2 if isinstance(twice, int) else twice / 2


def bil(x, y):
    """The bilinear form of twice the sum of the pairwise products."""
    return sum(x) * sum(y) - sum(a * b for a, b in zip(x, y))


def orthant_angles(top=12):
    """Reflection in the face x_1 = 0 of the orthant, and the angle between two faces, for N variables."""
    for N in range(3, top + 1):
        alpha = Fraction(2, N - 2)
        x = [Fraction(k * k + 1) for k in range(N)]
        y = [-x[0]] + [t + alpha * x[0] for t in x[1:]]
        assert pairs(y) == pairs(x)
        normal = [[1 - (N - 1) * (j == i) for j in range(N)] for i in range(2)]
        assert bil(x, normal[0]) == (N - 1) * x[0] and bil(normal[0], normal[1]) > 0
        cos2 = Fraction(bil(normal[0], normal[1]) ** 2, bil(normal[0], normal[0]) * bil(normal[1], normal[1]))
        assert cos2 == Fraction(1, (N - 2) ** 2)
        assert (alpha.denominator == 1) == (N <= 4)        # 2 cos(theta) = 2/(N-2) is an integer only for N = 3, 4


def rho(x):
    """Five variables: the reflection in x_4 + x_5 = 0."""
    c = x[3] + x[4]
    return (x[0] + c, x[1] + c, x[2] + c, -x[4], -x[3])


def reduce5(x):
    """Sort, and reflect while x_4 + x_5 < 0.  The sum of the entries drops at every reflection."""
    x = tuple(sorted(x, reverse=True))
    while x[3] + x[4] < 0:
        before = sum(x)
        x = tuple(sorted(rho(x), reverse=True))
        assert 0 < sum(x) < before
    return x


def region5(n):
    """Quintuples with every x_i + x_j >= 0 and sum of pairwise products n.

    Returns their mass (weight 2^-j when j of the ten sums vanish), the number of positive
    quintuples, and the number of quintuples with a negative entry."""
    mass, positive, negative = Fraction(0), 0, 0
    for x1 in range(1, n + 1):
        for x2 in range(x1 + 1):
            if x1 * x2 > n:
                break
            for x3 in range(x2 + 1):
                for x4 in range(x3 + 1):
                    for x5 in range(-x4, x4 + 1):
                        x = (x1, x2, x3, x4, x5)
                        if pairs(x) != n:
                            continue
                        orders = factorial(5)
                        for c in Counter(x).values():
                            orders //= factorial(c)
                        j = sum(1 for a, b in combinations(x, 2) if a + b == 0)
                        mass += Fraction(orders, 2 ** j)
                        positive += orders * (x5 > 0)
                        negative += orders * (x5 < 0)
    return mass, positive, negative


def jacobi(a, m):
    a %= m
    sign = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if m % 8 in (3, 5):
                sign = -sign
        a, m = m, a
        if a % 4 == 3 and m % 4 == 3:
            sign = -sign
        a %= m
    return sign if m == 1 else 0


def l_minus_one(n):
    """L(-1, chi) for the quadratic character of Q(sqrt(2n)), n odd and squarefree (conductor 8n)."""
    D = 8 * n
    total = Fraction(0)
    for a in range(1, D, 2):
        t = Fraction(a, D)
        total += jacobi(2 * n, a) * (t * t - t + Fraction(1, 6))
    return -Fraction(D, 2) * total


def five_region(box=5):
    """The region x_i + x_j >= 0 in five variables."""
    # the reflection is integral and preserves the form
    u = (1, 1, 1, -1, -1)
    for x in product(range(-3, 4), repeat=5):
        assert pairs(rho(x)) == pairs(x) and rho(rho(x)) == x
        assert rho(x) == tuple(a + Fraction(bil(x, u), 2) * b for a, b in zip(x, u))
    # the ten walls x_i + x_j = 0 are orthogonal when they share an index and parallel at infinity otherwise
    wall = {p: tuple(1 - 2 * (k in p) for k in range(5)) for p in combinations(range(5), 2)}
    for p, q in combinations(wall, 2):
        assert bil(wall[p], wall[p]) == -4
        assert bil(wall[p], wall[q]) == (0 if set(p) & set(q) else 4)
    # the apex (1,1,1,1,-1) is not equivalent to a nonnegative quintuple: every sum - x_j is even for it
    units = [tuple(int(i == j) for j in range(5)) for i in range(5)]
    w = (1, 1, 1, 1, -1)
    assert pairs(w) == 2 and all(bil(w, e) % 2 == 0 for e in units)
    nonnegative = [x for x in product(range(3), repeat=5) if pairs(x) == 2]
    assert set(tuple(sorted(x)) for x in nonnegative) == {(0, 0, 0, 1, 2)}
    assert any(bil((2, 1, 0, 0, 0), e) % 2 for e in units)
    # Lorentzian coordinates: y_0 = x_1+x_2+x_3+x_4+2x_5, y_i = x_i+x_5
    for x in product(range(-3, 4), repeat=5):
        y = (sum(x) + x[4],) + tuple(x[i] + x[4] for i in range(4))
        assert y[0] ** 2 - sum(t * t for t in y[1:]) == 2 * pairs(x) and sum(y) % 2 == 0
        inside = all(a + b >= 0 for a, b in combinations(x, 2))
        assert inside == (min(y[1:]) >= 0 and all(y[0] >= a + b for a, b in combinations(y[1:], 2)))
    # every integer point of a box with positive sum of products is carried into the region,
    # and every primitive isotropic vector to (1,0,0,0,0)
    moved = cusps = 0
    for x in product(range(-box, box + 1), repeat=5):
        if sum(x) > 0 and pairs(x) > 0:
            y = reduce5(x)
            assert y[3] + y[4] >= 0 and pairs(y) == pairs(x)
            moved += 1
        elif sum(x) > 0 and pairs(x) == 0 and reduce(gcd, x) == 1:
            assert reduce5(x) == (1, 0, 0, 0, 0)
            cusps += 1
    return moved, cusps


def kappa(n, k):
    """Number of integer quadruples z of sum zero, modulo k, with |z|^2 / 2 = -n modulo k."""
    count = 0
    for z2, z3, z4 in product(range(k), repeat=3):
        z5 = -(z2 + z3 + z4)
        count += ((z2 * z2 + z3 * z3 + z4 * z4 + z5 * z5) // 2 + n) % k == 0
    return count


def kappa_local(n, k):
    """The same number from the prime powers dividing k, for n odd and squarefree."""
    value, p = 1, 2
    while k > 1:
        if k % p == 0:
            l = 0
            while k % p == 0:
                k, l = k // p, l + 1
            if p == 2:
                value *= 3 * 2 ** (2 * l - 1)
            elif n % p:
                value *= p ** (2 * l) + jacobi(2 * n, p) * p ** (2 * l - 1)
            else:
                value *= p * p if l == 1 else p ** (2 * l) - p ** (2 * l - 2)
        p += 1
    return value


def simplex5(n):
    """Quintuples x_1 >= x_2 >= x_3 >= x_4 >= |x_5| with sum of products n, with the order of the stabilizer."""
    out = []
    for x1 in range(1, n + 1):
        for x2 in range(x1 + 1):
            if x1 * x2 > n:
                break
            for x3 in range(x2 + 1):
                for x4 in range(x3 + 1):
                    for x5 in range(-x4, x4 + 1):
                        x = (x1, x2, x3, x4, x5)
                        if pairs(x) == n:
                            order = 2 ** sum(1 for a, b in combinations(x, 2) if a + b == 0)
                            for c in Counter(x).values():
                                order *= factorial(c)
                            out.append((x, order))
    return out


def five_proof(top=100):
    """Squarefree L-value formula and its local and cusp counts."""
    for n in range(1, top, 2):
        if all(n % (p * p) for p in range(2, isqrt(n) + 1)):
            assert region5(n)[0] == -Fraction(5, 4) * l_minus_one(n), n
    assert region5(1)[0] == Fraction(5, 4) and l_minus_one(1) == -1
    # the local counts
    for n in (1, 3, 5, 7, 15, 21):
        for k in range(1, 31):
            assert kappa(n, k) == kappa_local(n, k), (n, k)
    # unfolding: pairs (x, w) with <x, w> = k, counted with weights, number kappa_n(k) / 48
    radius = 5
    isotropic = [w for w in product(range(-radius, radius + 1), repeat=5)
                 if sum(w) > 0 and pairs(w) == 0 and reduce(gcd, w) == 1]
    for n in (1, 3, 5):
        points = simplex5(n)
        assert sum(Fraction(1, order) for x, order in points) == region5(n)[0] / 120
        for k in (1, 2, 3):
            # an isotropic w with <x, w> = k has length at most k (sum + length of x) / 2n
            assert all(k * (sum(x) + sqrt(sum(t * t for t in x))) < 2 * n * (radius + 1) for x, order in points)
            total = sum(Fraction(sum(1 for w in isotropic if bil(x, w) == k), order) for x, order in points)
            assert total == Fraction(kappa(n, k), 48), (n, k)


def five_masses(top=200):
    """Compare every chamber mass with five squares, then apply the odd divisor and L-value formulas."""
    limit = 2 * top
    squares = [i * i for i in range(-isqrt(limit), isqrt(limit) + 1)]
    ways = [1] + [0] * limit
    for _ in range(5):
        following = [0] * (limit + 1)
        for t in squares:
            for j in range(limit - t + 1):
                following[j + t] += ways[j]
        ways = following

    for n in range(1, top + 1):
        mass = region5(n)[0]
        assert 32 * mass == ways[2 * n], n
        if n % 2 == 0:
            continue
        radius = isqrt(2 * n - 1)
        divisor_sum = sum(sum(divisors(2 * n - t * t)) for t in range(-radius, radius + 1))
        assert 32 * mass == ways[2 * n] == 8 * divisor_sum, n

        # n = m f^2, m squarefree. Check the local factors including primes dividing m.
        m = n
        powers = []
        p = 3
        while p * p <= m:
            v = 0
            while m % (p * p) == 0:
                m //= p * p
                v += 1
            if v:
                powers.append((p, v))
            p += 2
        correction = 1
        for p, v in powers:
            sigma = sum(p ** (3 * j) for j in range(v + 1))
            previous = sigma - p ** (3 * v)
            correction *= sigma - jacobi(8 * m, p) * p * previous
        assert mass == -Fraction(5, 4) * l_minus_one(m) * correction, n


def residue_cover():
    """For n > 56, find d from a triple of sum 13. Check the finite complement separately."""
    starts = {}
    for a in range(1, 13):
        for b in range(a, 13):
            c = 13 - a - b
            if c < b:
                continue
            e = a*b + a*c + b*c
            residue = e % 13
            starts[residue] = min(starts.get(residue, e), e)
    assert len(starts) == 13 and max(starts.values()) == 56
    assert pairs((1, 2, 4, 6)) == 56
    exceptions = [n for n, hit in enumerate(represented(55)) if n and not hit]
    return exceptions


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
    if N < 1:
        raise SystemExit("the verification bound must be positive")
    r, t = counts(N)
    closed = nonnegative_counts(N)
    for n in range(1, N + 1):
        tau = len(divisors(n))
        M, H = main_term(n), hurwitz(4 * n)
        assert M == main_term_product(n), n
        assert r[n] + 2 * t[n] + tau == M, n
        assert t[n] + Fraction(3, 2) * tau == 3 * H, n
        assert r[n] == M - 6 * H + 2 * tau, n
        assert closed[n] == r[n] + 4 * t[n] + 6 * tau == M + 6 * H + 2 * tau, n
    print(f"the positive and nonnegative counting formulas, and both mass identities, hold for 1 <= n <= {N}")

    L2 = sum(chi(k) / k ** 2 for k in range(1, 200000))
    print(f"mean value: sum M(n) / N^2 = {sum(main_term(n) for n in range(1, N + 1)) / N ** 2:.4f}"
          f" and sum r(n) / N^2 = {sum(r) / N ** 2:.4f} at N = {N};  (3/4) L(2,chi) = {0.75 * L2:.4f}")
    lob = 1.0149416064096536          # volume of the regular ideal tetrahedron, 3 * Lobachevsky(pi/3)
    print(f"            volume of the tetrahedron / sqrt(3) = {lob / sqrt(3):.4f}")

    print(f"face contribution: -2 sum t(n) / N^(3/2) = {-2*sum(t)/N**1.5:.4f}; limit = {-4*pi/3:.4f}")

    Z = 20000
    hit = represented(Z)
    missing = [n for n in range(1, Z + 1) if not hit[n]]
    assert all((r[n] == 0) == (not hit[n]) for n in range(1, min(N, Z) + 1))
    print(f"not represented up to {Z}: {missing}  ({len(missing)} integers)")
    big = 10 ** 6
    fast = represented_small(big)
    assert [n for n in range(1, big + 1) if not fast[n]] == missing
    assert residue_cover() == missing
    print(f"sum-13 cover proves representation for every n >= 57; direct sieve agrees through {big}")

    orthant_angles()
    print("N variables: two faces of the orthant meet at the angle with cosine 1/(N-2),"
          " and the reflection in a face is integral only for N = 3, 4")
    moved, cusps = five_region()
    print(f"five variables: the region x_i + x_j >= 0 is right-angled, {moved} quintuples in a box reduce into it,")
    print(f"                and {cusps} isotropic vectors reduce to (1,0,0,0,0)")
    five_proof()
    five_masses()
    print("                32 times the mass equals the five-square count for all n <= 200;")
    print("                the divisor sum, local factors and cusp unfolding agree with enumeration")


if __name__ == "__main__":
    main()
