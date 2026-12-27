"""Exact finite checks accompanying the general arguments in the paper.

Uses only the Python standard library. Derives support intervals directly
in the original budget-constrained t parameter, independently of the
change of variables in the proof. No sampling or floating point.
"""
from ouropen_emit import Emitter
from fractions import Fraction as F
from itertools import combinations


def check(ok, msg):
    if not ok:
        raise AssertionError(msg)


def dot(a, b):
    check(len(a) == len(b), "dot dimension")
    return sum((x*y for x, y in zip(a, b)), F(0))


def mul(A, b):
    return [dot(row, b) for row in A]


def sub(A, indices):
    return [[A[i][j] for j in indices] for i in indices]


def inverse(A):
    # Gauss-Jordan. Positive successive pivots certify positive definiteness
    # for symmetric matrices by the leading principal minor criterion.
    n = len(A)
    check(n and all(len(row) == n for row in A), "square matrix")
    check(all(A[i][j] == A[j][i] for i, j in combinations(range(n), 2)), "symmetry")
    R = [[F(x) for x in row] + [F(i == j) for j in range(n)]
         for i, row in enumerate(A)]
    for i in range(n):
        p = R[i][i]
        check(p > 0, "nonpositive pivot")
        R[i] = [x/p for x in R[i]]
        for j in range(n):
            if j != i:
                f = R[j][i]
                if f:
                    R[j] = [x-f*y for x, y in zip(R[j], R[i])]
    return [row[n:] for row in R]


def subsets(n):
    for k in range(1, n+1):
        yield from combinations(range(n), k)


def kind(A):
    B = inverse(A)
    pairs = list(combinations(range(len(A)), 2))
    if all(A[i][j] >= 0 and B[i][j] <= 0 for i, j in pairs):
        return 'A'
    if pairs and all(A[i][j] <= 0 for i, j in pairs):
        return 'B'
    return 'excluded'


def blocks(C):
    unseen = set(range(len(C)))
    while unseen:
        K = [min(unseen)]
        unseen.remove(K[0])
        for i in K:
            new = sorted(j for j in unseen if C[i][j])
            K.extend(new)
            unseen.difference_update(new)
        yield sorted(K), kind(sub(C, sorted(K)))


def feasible(conditions):
    # Intersection with t >= 0 of linear half-lines p+q*t >= 0 or > 0.
    lo, hi, left, right = F(0), None, True, False
    for p, q, strict in conditions:
        if q == 0:
            if p < 0 or (strict and p == 0):
                return None
            continue
        cut = -p/q
        if q > 0:
            if cut > lo:
                lo, left = cut, not strict
            elif cut == lo and strict:
                left = False
        elif hi is None or cut < hi:
            hi, right = cut, not strict
        elif cut == hi and strict:
            right = False
    if hi is not None and (hi < lo or (hi == lo and not (left and right))):
        return None
    return lo, hi, left, right


def path(C, D, mu):
    n = len(C)
    inverse(C)
    check(len(mu) == len(D) == len(set(mu)) == n and min(D) > 0, "data")
    Q = [[F(D[i])*C[i][j]*D[j] for j in range(n)] for i in range(n)]
    pieces = []
    ties = None
    for S in subsets(n):
        # Q_SS w_S = lambda*1 + t*mu_S, sum(w_S) = 1.
        B = inverse(sub(Q, S))
        c = mul(B, [1]*len(S))
        d = mul(B, [mu[i] for i in S])
        l0, l1 = 1/sum(c), -sum(d)/sum(c)
        w0 = [F(0)]*n
        w1 = [F(0)]*n
        for k, i in enumerate(S):
            w0[i], w1[i] = l0*c[k], d[k]+l1*c[k]
        check(sum(w0) == 1 and sum(w1) == 0, "budget")
        gap = [(dot(row, w0)-l0, dot(row, w1)-mu[i]-l1)
               for i, row in enumerate(Q)]
        check(all(gap[i] == (0, 0) for i in S), "active stationarity")
        interval = feasible([(w0[i], w1[i], True) if i in S else (*gap[i], False)
                             for i in range(n)])
        if interval is None:
            continue
        lo, hi, left, right = interval
        support = tuple(i+1 for i in S)
        pieces.append((lo, hi, left, right, support))
        if lo == 0 and left:
            check(ties is None and dot(w0, mul(Q, w0)) == l0, "minimum variance")
            ties = tuple(i+1 for i in range(n) if gap[i][0] == 0)
    # Include even singleton supports at knots. Check exact partition [0,infinity).
    pieces.sort(key=lambda z: (z[0], z[1] != z[0]))
    check(ties is not None and pieces[0][0] == 0 and pieces[0][2], "initial support")
    check(pieces[-1][1] is None, "unbounded tail")
    for p, r in zip(pieces, pieces[1:]):
        check(p[1] == r[0] and p[3] != r[2], "gap or overlap at knot")
    return pieces, ties


def open_path(pieces):
    return [(lo, hi, S) for lo, hi, _, _, S in pieces if lo != hi]


def certificate(C, D, mu, u, x, gap, time):
    b = [F(1)/v for v in D]
    q = [(v+u)*r for v, r in zip(mu, b)]
    check([v-r for v, r in zip(mul(C, x), q)] == gap, "incorrect gap")
    check(min(x+gap) >= 0 and dot(x, gap) == 0, "complementarity")
    check(dot(b, x)*time == 1, "parameter conversion")


def examples():
    h, r, s = F(1, 2), F(1, 4), F(2, 5)
    C = [[1, h, -r], [h, 1, 0], [-r, 0, 1]]
    D, mu = [F(5, 2), 1, 1], [F(49, 40), 1, 0]
    check(kind(C) == 'excluded', "mixed signs")
    pp, _ = path(C, D, mu)
    knots = [0, F(15, 17), 1, F(10, 9), F(200, 9), None]
    supports = [(1, 2, 3), (2, 3), (2,), (1, 2), (1,)]
    check(open_path(pp) == list(zip(knots, knots[1:], supports)), "three-asset path")
    certificate(C, D, mu, F(-151, 160), [F(9, 80), 0, 0], [0, 0, F(293, 320)], knots[4])
    certificate(C, D, mu, F(-1, 10), [0, F(9, 10), 0], [0, 0, F(1, 10)], knots[3])
    certificate(C, D, mu, 0, [0, 1, 0], [F(1, 100), 0, 0], knots[2])
    certificate(C, D, mu, F(1, 15), [0, F(16, 15), F(1, 15)], [0]*3, knots[1])
    check(mul(C, [F(i, 55) for i in (12, 49, 58)]) == [s, 1, 1], "ray")
    C = [[1, r, s, s], [r, 1, s, s], [s, s, 1, r], [s, s, r, 1]]
    D = [F(1000, 639), h, 1, 1]
    a = [F(119999, 100000)]*2 + [F(3, 2), F(9, 4)]
    mu = [d*v for d, v in zip(D, a)]
    check(kind(C) == 'excluded' and inverse(C)[0][1] > 0, "positive inverse entry")
    check(all(kind(sub(C, S)) == 'A' for S in combinations(range(4), 3)), "triples")
    pp, _ = path(C, D, mu)
    rows = [
        (F(1, 10), [F(2447, 1845000), F(337253, 1845000), F(235487, 230625),
                    F(466112, 230625)], [0]*4, F(615000000, 2096287211)),
        (F(0), [0, 0, 1, 2], [F(1, 100000)]*2+[0, 0], F(1, 3)),
        (F(-1, 10), [F(3, 24800), 0, F(71297, 77500), F(148797, 77500)],
         [0, F(337303, 2480000), 0, 0], F(24800000, 70431997))]
    for row, expected in zip(rows, [(1, 2, 3, 4), (3, 4), (1, 3, 4)]):
        certificate(C, D, mu, *row)
        t = row[-1]
        check([S for lo, hi, S in open_path(pp) if lo < t and (hi is None or t < hi)]
              == [expected], "interior support")
    print("Both re-entry examples verified in the original simplex parameter.")
    numerators = [v * 1240000 for v in rows[-1][1]]
    check(numerators == [150, 0, 1140752, 2380752], "last certificate")
    return int(numerators[0])


def sharpness():
    h, r, s = F(1, 2), F(1, 4), F(1, 3)
    parts = [[[1, h, h*s], [h, 1, s], [h*s, s, 1]],
             [[1, -h], [-h, 1]], [[1]], [[1, r], [r, 1]]]
    n = sum(map(len, parts))
    C = [[0]*n for _ in range(n)]
    start = 0
    for A in parts:
        for j, row in enumerate(A):
            C[start+j][start:start+len(A)] = row
        start += len(A)
    kinds = list(blocks(C))
    check([k for K, k in kinds] == ['A', 'B', 'A', 'A'], "mixed components")
    bound = 2*n-sum(1 if k == 'A' else len(K) for K, k in kinds)
    a = mul(C, list(range(1, n+1)))
    counts = []
    for b2, T in [(r, (1, 4, 5, 6, 7)), (h, (1, 2, 4, 5, 6, 7))]:
        b = [1, b2, F(1, 12), 1, 1, 1, 1, F(1, 8)]
        D = [F(1)/v for v in b]
        mu = [v*d for v, d in zip(a, D)]
        pp, ties = path(C, D, mu)
        check(ties == T and pp[0][-1] == (1, 4, 5, 6, 7), "minimum variance ties")
        L = len(open_path(pp))
        check(L == 2*n-len(T) == bound-(b2 == h), "sharp support count")
        for i in range(1, n+1):
            hits = [k for k, piece in enumerate(pp) if i in piece[-1]]
            check(hits == list(range(min(hits), max(hits)+1)), "disconnected holding")
        counts.append(L)
        print("Eight assets: T =", T, "and L =", L)


    return counts


def minimal_failures():
    def f(k):
        return F(k, 2*(k+1))
    for m in range(1, 9):
        n = m+2
        C = [[1 if i == j else F(1, 2) for j in range(n)] for i in range(n)]
        C[0][1] = C[1][0] = (f(m-1)+f(m))/2
        check(inverse(C)[0][1] > 0, "full inverse")
        for S in subsets(n):
            if len(S) < n:
                check(kind(sub(C, S)) == 'A', "proper submatrix")
    print("All proper principal submatrices checked for family sizes 3 through 10.")


if __name__ == '__main__':
    first = examples()
    untied, tied = sharpness()
    minimal_failures()
    out = Emitter()
    out.emit('firstNumerator', first)
    out.emit('strictCount', untied)
    out.emit('tieCount', tied)
    out.save()
