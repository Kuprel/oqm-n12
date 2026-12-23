"""Exact Python mirror of math/TilesSystem.lean (sys, side) and of the kernel interval arithmetic
of math/DyadicInterval.lean and math/SlopeArith.lean, to pick the box and Y before running Lean."""
from fractions import Fraction as Fr

SN = 2 ** 128


def ediv(a, b):
    if b == 0: return 0
    return a // b if b > 0 else -(a // -b)


class DI:
    __slots__ = ('m', 'r')
    def __init__(s, m, r): s.m = m; s.r = r
    def add(a, b): return DI(a.m + b.m, a.r + b.r)
    def sub(a, b): return DI(a.m - b.m, a.r + b.r)
    def neg(a): return DI(-a.m, a.r)
    def mul(a, b): return DI(ediv(a.m * b.m, SN), (abs(a.m) * b.r + abs(b.m) * a.r + a.r * b.r) // SN + 2)
    def inv(a):
        d = (max(abs(a.m) - a.r, 0)) * abs(a.m)
        return DI(ediv(SN * SN, a.m), (SN * SN * a.r) // d + 2 if d else 2)
    def mag(a): return abs(a.m) + a.r
    def nz(a): return a.r < abs(a.m)
    @staticmethod
    def ofQ(q):
        q = Fr(q); return DI(ediv(q.numerator * SN, q.denominator), 1)


ZERO, ONE = DI(0, 0), DI(SN, 0)


def addL(s, t):
    if not s: return t
    if not t: return s
    return [a.add(b) for a, b in zip(s, t)] + (s[len(t):] if len(s) > len(t) else t[len(s):])


def subL(s, t):
    if not s: return [b.neg() for b in t]
    if not t: return s
    return [a.sub(b) for a, b in zip(s, t)] + (s[len(t):] if len(s) > len(t) else [b.neg() for b in t[len(s):]])


def lin(al, be, s, t):
    if not s: return [be.mul(b) for b in t]
    if not t: return [al.mul(a) for a in s]
    out = [al.mul(a).add(be.mul(b)) for a, b in zip(s, t)]
    if len(s) > len(t): out += [al.mul(a) for a in s[len(t):]]
    elif len(t) > len(s): out += [be.mul(b) for b in t[len(s):]]
    return out


class SO:
    """Slope object; with slopes=False it is the value-only IV."""
    __slots__ = ('v', 's', 'ok')
    def __init__(a, v, s, ok): a.v = v; a.s = s; a.ok = ok
    def __add__(a, b): return SO(a.v.add(b.v), addL(a.s, b.s), a.ok and b.ok)
    def __sub__(a, b): return SO(a.v.sub(b.v), subL(a.s, b.s), a.ok and b.ok)
    def __neg__(a): return SO(a.v.neg(), [d.neg() for d in a.s], a.ok)
    def __mul__(a, b): return SO(a.v.mul(b.v), lin(a.v, b.v, b.s, a.s), a.ok and b.ok)
    def inv(a):
        w = a.v.mul(a.v); k = w.inv().neg()
        return SO(a.v.inv(), [k.mul(d) for d in a.s], a.ok and a.v.nz() and w.nz())
    @staticmethod
    def ofQ(q): return SO(DI.ofQ(q), [], True)


class R:
    """A plain number type (mpmath mpf or Fraction) with the same interface."""
    @staticmethod
    def ofQ(q): return R.conv(Fr(q))
    conv = None


def inv(a): return a.inv() if hasattr(a, 'inv') else 1 / a


def program(x, K):
    """sys and side, exactly as in TilesSystem.lean; K.ofQ makes constants."""
    k0, k1, k2, kh = K.ofQ(0), K.ofQ(1), K.ofQ(2), K.ofQ(Fr(1, 2))
    def dot6(X, Y):
        acc = X[0] * Y[0]
        for i in range(1, 6): acc = acc + X[i] * Y[i]
        return acc
    def nu(a): return [a[0] * a[0], a[1] * a[1], a[2] * a[2], a[0] * a[1], a[0] * a[2], a[1] * a[2]]
    def rev3(a): return [a[2], a[1], a[0]]
    al, cr, ci, dr, di = x[1], x[2], x[3], x[4], x[5]
    c = [al * al + ci * ci + cr * cr + di * di + dr * dr,
         al * cr + ci * di + cr * dr + cr,
         k2 * (al * dr) - ci * ci + cr * cr,
         k2 * (ci * ci) + k2 * (cr * cr) + k1,
         al * ci - ci * dr + ci + cr * di,
         k2 * (al * di) + k2 * (ci * cr)]
    p0, p1, p2, p3, q1, q2 = c
    a_ = p1 * p1 + q1 * q1; b_ = p2 * p2 + q2 * q2
    d01 = k2 * (p0 * p1); d02 = k2 * (p0 * p2); d13 = k2 * (p1 * p3)
    e12 = k2 * (p1 * p2) + k2 * (q1 * q2)
    f11 = k2 * (p1 * p1) - k2 * (q1 * q1)
    g33 = k2 * (p0 * p3) + f11
    g34 = d01 + k2 * (p1 * p2) - k2 * (q1 * q2)
    g35 = k2 * (p1 * p1) + k2 * (p2 * p3) + k2 * (q1 * q1)
    g44 = k2 * (p0 * p0) + k2 * (p2 * p2) - k2 * (q2 * q2)
    p00 = p0 * p0
    G = [[p00, a_, b_, d01, d02, e12], [a_, p3 * p3, a_, d13, f11, d13], [b_, a_, p0 * p0, e12, d02, d01],
         [d01, d13, e12, g33, g34, g35], [d02, f11, d02, g34, g44, g34], [e12, d13, d01, g35, g34, g33]]
    def gmul(Y): return [dot6(G[m], Y) for m in range(6)]
    l = [c[0], c[3], c[0], k2 * c[1], k2 * c[2], k2 * c[1]]
    u = [x[25], x[26], x[25], x[28], x[27], x[28]]
    Gu = gmul(u); uu = dot6(u, Gu); iuu = inv(uu)
    n = [k0, k1, k0, x[7], x[6], x[7]]
    cu = dot6(n, Gu) * iuu
    w = [n[i] - cu * u[i] for i in range(6)]
    Gw = gmul(w); ww = dot6(w, Gw); iww = inv(ww)
    g11 = G[0][0] - k2 * G[0][2] + G[2][2]
    g12 = G[0][3] - G[0][5] - G[2][3] + G[2][5]
    g22 = G[3][3] - k2 * G[3][5] + G[5][5]
    is_ = inv(x[8])
    def omap(X):
        y1 = (X[0] - X[2]) * kh; y2 = (X[3] - X[5]) * kh
        z1 = (g22 * y2 + g12 * y1) * is_
        z2 = (-(g12 * y2) - g11 * y1) * is_
        gu = k2 * (dot6(Gu, X) * iuu); gw = k2 * (dot6(Gw, X) * iww)
        h02 = -((X[0] + X[2]) * kh); h35 = -((X[3] + X[5]) * kh)
        return [h02 + (gu * u[0] + gw * w[0]) + z1, -X[1] + (gu * u[1] + gw * w[1]),
                h02 + (gu * u[2] + gw * w[2]) - z1, h35 + (gu * u[3] + gw * w[3]) + z2,
                -X[4] + (gu * u[4] + gw * w[4]), h35 + (gu * u[5] + gw * w[5]) - z2]
    A = [[k1, x[9], x[10]], [x[15], k1, x[15]], [k1, x[19], x[20]]]
    B = [[x[11], x[12], x[13]], [x[16], x[17], x[16]], [x[21], x[22], x[23]]]
    L = [x[14], x[18], x[24]]
    def dvec(a, b, lm):
        X = nu(a); Y = omap(nu(b))
        return [X[i] - lm * Y[i] for i in range(6)]
    def mvec(a, b, lm):
        X = nu(a); Y = omap(nu(b))
        S = [X[i] + lm * Y[i] for i in range(6)]
        GS = gmul(S); lS = dot6(l, S)
        return [GS[i] - l[i] * lS for i in range(6)]
    def fac(k):
        a, b = A[k // 4], B[k // 4]
        return [(a, b), (rev3(b), a), (rev3(a), rev3(b)), (b, rev3(a))][k % 4]
    pairs = {(0, 1), (1, 0), (2, 5), (5, 2), (3, 6), (6, 3), (7, 8), (8, 7)}
    def rt72(i, j):
        if i == j: return 16 if i == 4 else 7
        return 7 if (i, j) in pairs else -2
    def rhoE(e, i, j):
        return (k1 - e) * K.ofQ(Fr(rt72(i, j), 72)) + (e * K.ofQ(Fr(1, 9)) if i == j else k0)
    facs = [fac(k) for k in range(12)]
    def dsum(i, j):
        ts = [p[0][i // 3] * p[1][i % 3] * (p[0][j // 3] * p[1][j % 3]) for p in facs]
        acc = ts[0]
        for t in ts[1:]: acc = acc + t
        return acc
    orbs = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 8), (1, 1), (1, 4), (1, 7), (4, 4)]
    d0 = dvec(A[0], B[0], L[0]); d1 = dvec(A[1], B[1], L[1]); d2 = dvec(A[2], B[2], L[2])
    sysv = [rhoE(x[0], i, j) - dsum(i, j) for (i, j) in orbs] + [
        x[8] * x[8] - (g11 * g22 - g12 * g12),
        Gu[0] + Gu[2] - k2 * c[0], Gu[1] - c[3], Gu[4] - k2 * c[2], Gu[3] + Gu[5] - k2 * (k2 * c[1]),
        d0[0], d0[1], d0[3], d0[4], d0[5], d1[1], d1[4], d1[3], d2[0], d2[1], d2[2], d2[3], d2[5]]
    m0 = mvec(A[0], B[0], L[0]); m1 = mvec(A[1], B[1], L[1]); m2 = mvec(A[2], B[2], L[2])
    la = [dot6(l, nu(A[r])) for r in range(3)]; lb = [dot6(l, nu(B[r])) for r in range(3)]
    trP = k2 * c[0] + c[3]
    frob = k2 * (c[0] * c[0]) + c[3] * c[3] + k2 * (c[2] * c[2]) + K.ofQ(4) * (c[1] * c[1]) + \
        K.ofQ(4) * (c[4] * c[4]) + k2 * (c[5] * c[5])
    sidev = [dot6(u, Gu), dot6(w, Gw), m0[2], m1[0] + m1[2], m2[4], la[0], la[1], la[2], lb[0], lb[1], lb[2],
             trP * trP - frob,
             K.ofQ(4) * (la[0] * lb[0] + la[1] * lb[1] + la[2] * lb[2]) - x[0] * (trP * trP) * K.ofQ(Fr(1, 9))]
    return sysv, sidev
