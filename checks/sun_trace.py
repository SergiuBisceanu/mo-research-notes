"""Reproduce the signed resultants in the table and compare with integer determinants."""
from math import comb, isqrt

def det(rows):
    a = [r[:] for r in rows]
    sign = previous = 1
    for i in range(len(a) - 1):
        pivot = next((h for h in range(i, len(a)) if a[h][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[pivot], a[i] = a[i], a[pivot]
            sign *= -1
        for h in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                u = a[i][i]*a[h][k] - a[h][i]*a[i][k]
                a[h][k], r = divmod(u, previous)
                assert r == 0
        previous = a[i][i]
    return sign*a[-1][-1] if a else 1

def times_s(row, monic):
    return [x-row[-1]*v for x,v in zip([0]+row[:-1], monic[:-1])]

def norm(row, monic):
    rows = []
    for _ in row:
        rows.append(row)
        row = times_s(row, monic)
    return det(rows)

def polynomials(signs):
    m = len(signs)//2
    # Lists of coefficients start at the constant term. P_j = V_j + V_(j-1).
    last, v = [0]*m, [1]+[0]*(m-1)
    a = [0]*m
    for j in range(m):
        b = (signs[j+1]-(-1)**j)//2
        a = [t+b*(x+y) for t,x,y in zip(a, v, last)]
        if j+1 < m:
            last,v = v,[x-y for x,y in zip([0]+v[:-1],last)]
    return a,v

def check(p):
    m,n = (p-1)//4, (p-1)//2
    g = next(t for t in range(2,p) if len({pow(t,j,p) for j in range(p-1)}) == p-1)
    squares = {i*i%p for i in range(1,n+1)}
    def chi(u):
        return 0 if u%p == 0 else (1 if u%p in squares else -1)
    a = [chi(pow(g,2*j,p)+g) for j in range(n)]
    A,V = polynomials(a)
    q = norm([x-A[-1]*y for x,y in zip(A,V)][:-1], V)
    f = sum((-1)**i*c for i,c in enumerate(a))
    assert f == (n*comb(n,m)*g**m+n)%p-n
    r = 1
    for j in range(1,m):
        r = (r*n*comb(n,j)*g**j*pow(2*(g**(2*j)-1),-1,p))%p
    assert q%p == r
    for sign,d in [(1,g),(-1,pow(g,3,p))]:
        original = det([[chi(i*i+d*j*j) for j in range(n+1)] for i in range(n+1)])
        assert original == sign*n*f*2**(n-2)*m*q*q != 0
    return g,q

if __name__ == '__main__':
    table = {5:(2,1),13:(2,1),17:(3,1),29:(2,-13),37:(2,-9),41:(6,18)}
    primes = [p for p in range(5,402,4) if all(p%d for d in range(2,isqrt(p)+1))]
    for p in primes:
        pair = check(p)
        if p in table:
            assert pair == table[p]
            print(p, *pair)
    print(f'Checked {len(primes)} primes through {primes[-1]} with two column orders each.')
