"""Exact threshold for white noise on the Tiles state (computer-assisted proof).

rho_e = (1 - e) rho_T + e 1/9,  rho_T = (1 - P)/4,  P the projector onto the Tiles UPB.

The script proves, with interval arithmetic on exact integers (no floating point is trusted), that the square
system F(x) = 0 below has exactly one solution x* in a small box around the certificate point. Write e* for
its first coordinate. At x*:

  * the projectors onto ten real product vectors (three orbits of g|ij> = |2-j, i>) sum to rho_{e*}, so rho_e
    is separable for every e >= e* (mix with the separable state 1/9);
  * O, a real linear map on real symmetric 3x3 matrices built from x*, is an isometry for
    G(X, Y) = Re tr(P X P Y), P = H^2, fixes the element u with G(u, .) = tr(Re P .), and satisfies
    O^2 = Ad_R (Ad_R X = R X R, R reversing coordinates). The map T(H Z H) = H O(Z) H on complex symmetric Z,
    zero on the orthogonal complement, is then a partial isometry, so a contraction; and each of the ten
    vectors satisfies nu(a) = lambda O nu(b), nu(a) = a a^T, which makes Re pairing(T, align(sigma)) = tr sigma
    for its filtered projector sigma. So the realignment excess of (H, T) vanishes at e*; it is negative for the
    separable state 1/9; being affine in e, it is positive for all e < e*.

Conclusion: filtered realignment (one copy, filters A = B = H) detects rho_e exactly when e < e*, and rho_e is
separable exactly when e >= e*. The certificate only supplies rationals: the point, the radius and a
preconditioner. Run from the repository root:  python3 check_tiles.py
"""
import json
from fractions import Fraction as Fr

K = 480                      # fixed-point precision: interval endpoints are integers times 2^-K
ONE = 1 << K


class I:
    """Closed interval [lo, hi] * 2^-K with lo, hi integers; every operation rounds outward."""
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi=None):
        self.lo = lo; self.hi = lo if hi is None else hi

    @staticmethod
    def of(q):
        q = Fr(q); n = q.numerator << K; d = q.denominator
        return I(n // d, -((-n) // d))

    def __add__(s, o):
        o = cv(o); return I(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__

    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o): return s + (-cv(o))
    def __rsub__(s, o): return cv(o) + (-s)

    def __mul__(s, o):
        o = cv(o); p = (s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi)
        return I(min(p) >> K, -((-max(p)) >> K))
    __rmul__ = __mul__

    def inv(s):
        assert s.lo > 0 or s.hi < 0, 'division by an interval containing 0'
        if s.lo > 0: return I((ONE * ONE) // s.hi, -((-(ONE * ONE)) // s.lo))
        t = (-s).inv(); return -t

    def __truediv__(s, o): return s * cv(o).inv()
    def __rtruediv__(s, o): return cv(o) * s.inv()
    def mag(s): return max(abs(s.lo), abs(s.hi))
    def pos(s): return s.lo > 0
    def nonzero(s): return s.lo > 0 or s.hi < 0
    def hull(s, o): return I(min(s.lo, o.lo), max(s.hi, o.hi))
    def __repr__(s): return f'[{s.lo / ONE:.6g}, {s.hi / ONE:.6g}]'


def cv(x): return x if isinstance(x, I) else I.of(x)


class D:
    """Forward-mode derivative (value, gradient) over any number type with + - * /."""
    __slots__ = ('v', 'g')

    def __init__(self, v, g): self.v = v; self.g = g
    def __add__(s, o):
        if isinstance(o, D): return D(s.v + o.v, [a + b for a, b in zip(s.g, o.g)])
        return D(s.v + o, s.g)
    __radd__ = __add__
    def __neg__(s): return D(-s.v, [-a for a in s.g])
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if isinstance(o, D): return D(s.v * o.v, [s.v * b + o.v * a for a, b in zip(s.g, o.g)])
        return D(s.v * o, [a * o for a in s.g])
    __rmul__ = __mul__
    def __truediv__(s, o):
        if isinstance(o, D):
            r = 1 / o.v; q = s.v * r
            return D(q, [(a - q * b) * r for a, b in zip(s.g, o.g)])
        return D(s.v / o, [a / o for a in s.g])
    def __rtruediv__(s, o):
        r = 1 / s.v; q = o * r; return D(q, [-(q * r) * a for a in s.g])


# ---------- the Tiles state (exact rationals) ----------
def tiles_state():
    h = Fr(1, 2); t = Fr(1, 3)
    e = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    def kr(x, y): return [x[i] * y[j] for i in range(3) for j in range(3)]
    def sub(x, y): return [a - b for a, b in zip(x, y)]
    s = [1, 1, 1]
    vs = [(kr(e[0], sub(e[0], e[1])), h), (kr(e[2], sub(e[1], e[2])), h), (kr(sub(e[0], e[1]), e[2]), h),
          (kr(sub(e[1], e[2]), e[0]), h), (kr(s, s), t * t)]
    P = [[sum(w * v[i] * v[j] for v, w in vs) for j in range(9)] for i in range(9)]
    PP = [[sum(P[i][k] * P[k][j] for k in range(9)) for j in range(9)] for i in range(9)]
    assert PP == P, 'P is not a projector'
    return [[(Fr(int(i == j)) - P[i][j]) / 4 for j in range(9)] for i in range(9)]


RT = tiles_state()
PERM = {3 * i + j: 3 * (2 - j) + i for i in range(3) for j in range(3)}     # g|ij> = |2-j, i>
assert all(RT[PERM[i]][PERM[j]] == RT[i][j] for i in range(9) for j in range(9)), 'rho_T is not g-invariant'


def gpow(a, b, k):
    """g^k (a x b) as a 9-vector; g(a x b) = (R b) x a."""
    R = lambda v: [v[2], v[1], v[0]]
    for _ in range(k): a, b = R(b), a
    return [a[i] * b[j] for i in range(3) for j in range(3)]


def orbit_reps():
    """The 13 orbits of index pairs i <= j under g, each with its first pair as representative."""
    seen, reps = set(), []
    for i in range(9):
        for j in range(i, 9):
            if (i, j) in seen: continue
            orb, p = set(), (i, j)
            for _ in range(4):
                orb.add(tuple(sorted(p))); p = (PERM[p[0]], PERM[p[1]])
            seen |= orb; reps.append((i, j, sorted(orb)))
    return reps


REPS = orbit_reps()
assert len(REPS) == 13
DROP = (6, 9)                # decomposition equations implied by the others (check_invisible)

# real symmetric 3x3 matrices in coordinates X = (X00, X11, X22, X01, X02, X12)
IDX = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
def nu(a): return [a[0] * a[0], a[1] * a[1], a[2] * a[2], a[0] * a[1], a[0] * a[2], a[1] * a[2]]
def adR(X): return [X[2], X[1], X[0], X[5], X[4], X[3]]
EPLUS = [[1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 1]]   # Ad_R = +1
F5, F6 = [1, 0, -1, 0, 0, 0], [0, 0, 0, 1, 0, -1]                                          # Ad_R = -1


def ssum(it):
    it = iter(it); s = next(it)
    for v in it: s = s + v
    return s


def mm(A, B): return [[ssum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def tr(A): return A[0][0] + A[1][1] + A[2][2]


def structure(x, cfg):
    """Filter H, metric G, functional ell, unit u, second fixed vector w and the isometry O."""
    al, cr, ci, dr, di, t1, t2, s = x[1:9]
    HR = [[al, cr, dr], [cr, 1, cr], [dr, cr, al]]          # H = HR + i HI satisfies R H R = conj(H)
    HI = [[0, ci, di], [-ci, 0, ci], [-di, -ci, 0]]
    A1, A2, A3, A4 = mm(HR, HR), mm(HI, HI), mm(HR, HI), mm(HI, HR)
    PR = [[A1[i][j] - A2[i][j] for j in range(3)] for i in range(3)]
    PI = [[A3[i][j] + A4[i][j] for j in range(3)] for i in range(3)]
    E = []
    for (i, j) in IDX:
        M = [[0] * 3 for _ in range(3)]; M[i][j] = 1; M[j][i] = 1; E.append(M)
    RE = [mm(PR, M) for M in E]; IE = [mm(PI, M) for M in E]
    G = [[tr(mm(RE[m], RE[n])) - tr(mm(IE[m], IE[n])) for n in range(6)] for m in range(6)]
    ell = [tr(RE[m]) for m in range(6)]
    def Gv(X, Y): return ssum(X[m] * ssum(G[m][n] * Y[n] for n in range(6)) for m in range(6))
    # u in E+ with G(u, f) = ell(f) for f in E+ (on E- both sides vanish by the R-symmetry)
    A = [[Gv(f, g) for g in EPLUS] + [ssum(f[m] * ell[m] for m in range(6))] for f in EPLUS]
    for c in range(4):
        for r in range(c + 1, 4):
            q = A[r][c] / A[c][c]; A[r] = [a - q * b for a, b in zip(A[r], A[c])]
    y = [None] * 4
    for r in range(3, -1, -1):
        acc = A[r][4]
        for k in range(r + 1, 4): acc = acc - A[r][k] * y[k]
        y[r] = acc / A[r][r]
    u = [ssum(y[j] * EPLUS[j][m] for j in range(4)) for m in range(6)]
    fa, fb, fc = (EPLUS[k] for k in cfg['w_basis'])
    n = [fa[m] + t1 * fb[m] + t2 * fc[m] for m in range(6)]
    uu = Gv(u, u); cu = Gv(u, n) / uu
    w = [n[m] - cu * u[m] for m in range(6)]; ww = Gv(w, w)
    g11, g12, g22 = Gv(F5, F5), Gv(F5, F6), Gv(F6, F6)
    sig = cfg['J_sign']

    def O(X):
        """Reflection of E+ fixing span(u, w), plus the rotation J = sig s g^-1 eps of E- (J^2 = -1 when s^2 = det g)."""
        RX = adR(X)
        y1 = (X[0] - RX[0]) / 2; y2 = (X[3] - RX[3]) / 2          # X- = y1 F5 + y2 F6
        z1 = sig * (g22 * y2 + g12 * y1) / s
        z2 = sig * (-g12 * y2 - g11 * y1) / s
        gu = Gv(u, X) / uu; gw = Gv(w, X) / ww
        return [-(X[m] + RX[m]) / 2 + 2 * (gu * u[m] + gw * w[m]) + z1 * F5[m] + z2 * F6[m] for m in range(6)]
    return dict(G=G, Gv=Gv, ell=ell, u=u, w=w, O=O, detg=g11 * g22 - g12 * g12, s=s, uu=uu, ww=ww)


def unpack(x):
    e = x[0]
    a1 = [1, x[9], x[10]]; b1 = [x[11], x[12], x[13]]; l1 = x[14]
    a2 = [x[15], 1, x[15]]; b2 = [x[16], x[17], x[16]]; l2 = x[18]
    a3 = [1, x[19], x[20]]; b3 = [x[21], x[22], x[23]]; l3 = x[24]
    return e, [(a1, b1, l1), (a2, b2, l2), (a3, b3, l3)]


def F(x, cfg, with_extra=False):
    """25 equations: 11 decomposition entries, s^2 = det g, and nu(a) = lambda O nu(b) for the three orbit
    representatives (5 of 6 coordinates for orbits 1 and 3; 3 of the 4 coordinates in E+ for orbit 2)."""
    e, pairs = unpack(x)
    st = structure(x, cfg)
    vs = [gpow(a, b, k) for a, b, _ in pairs for k in range(4)]
    eqs = []
    for m, (i, j, _) in enumerate(REPS):
        if m in DROP: continue
        rho = (1 - e) * RT[i][j] + (e / 9 if i == j else 0)
        eqs.append(rho - ssum(v[i] * v[j] for v in vs))
    eqs.append(st['s'] * st['s'] - st['detg'])
    extra = []
    for k, (a, b, lam) in enumerate(pairs):
        X = nu(a); Y = st['O'](nu(b))
        Dv = [X[m] - lam * Y[m] for m in range(6)]
        # Both nu(a) and O nu(b) lie on the quadric G(Z, Z) = ell(Z)^2, so D^T M (X + lam Y) = 0 with
        # M = G - ell ell^T; the dropped coordinate is then zero when its coefficient below is nonzero.
        S = [X[m] + lam * Y[m] for m in range(6)]
        GS = [ssum(st['G'][m][n] * S[n] for n in range(6)) for m in range(6)]
        lS = ssum(st['ell'][n] * S[n] for n in range(6))
        MS = [GS[m] - st['ell'][m] * lS for m in range(6)]
        if k == 1:      # D lies in E+: coordinates along EPLUS
            coords = [Dv[0], Dv[1], Dv[4], Dv[3]]
            coef = [MS[0] + MS[2], MS[1], MS[4], MS[3] + MS[5]]
        else:
            coords, coef = Dv, MS
        d0 = cfg['drop'][k]
        eqs += [c for i_, c in enumerate(coords) if i_ != d0]
        extra.append(coef[d0])
    return (eqs, extra, st) if with_extra else eqs


def check_invisible():
    """B5 - B6 and B4 - B9 (B_m the 0/1 pattern of orbit m) vanish on every real product vector, so the residual
    rho_e - (sum of real product projectors), which also annihilates them (rho_T and 1 are such sums), has
    |B5| d5 = |B6| d6 and |B4| d4 = |B9| d9 for its orbit coefficients: d6 and d9 vanish when d4 and d5 do."""
    for (p, q) in ((5, 6), (4, 9)):
        N = {}
        for (i, j) in REPS[p][2]: N[(i, j)] = N.get((i, j), 0) + 1
        for (i, j) in REPS[q][2]: N[(i, j)] = N.get((i, j), 0) - 1
        coef = {}
        for (i, j), c in N.items():
            key = (tuple(sorted((i // 3, j // 3))), tuple(sorted((i % 3, j % 3))))
            coef[key] = coef.get(key, 0) + (1 if i == j else 2) * c
        assert all(v == 0 for v in coef.values()), f'B{p} - B{q} is visible'
    return True


def krawczyk(xt, r, Y, cfg):
    n = len(xt)
    Fx = F([I.of(q) for q in xt], cfg)
    box = [I.of(q - r).hull(I.of(q + r)) for q in xt]
    Xd = [D(box[k], [I(ONE) if j == k else I(0) for j in range(n)]) for k in range(n)]
    Jd, extra, st = F(Xd, cfg, with_extra=True)
    Yi = [[I.of(q) for q in row] for row in Y]
    rad = I.of(-r).hull(I.of(r)); worst = 0
    for i in range(n):
        acc = ssum(-(Yi[i][k] * Fx[k]) for k in range(n))
        for j in range(n):
            mij = ssum(Yi[i][k] * Jd[k].g[j] for k in range(n))
            acc = acc + ((I(ONE) if i == j else I(0)) - mij) * rad
        worst = max(worst, acc.mag())
        assert acc.mag() < I.of(r).lo, f'Krawczyk test fails in coordinate {i}'
    return box, Xd, extra, st, worst


def main():
    C = json.load(open('output/tiles_certificate.json'))
    cfg = C['config']
    xt = [Fr(s) for s in C['x']]; r = Fr(C['radius']); Y = [[Fr(s) for s in row] for row in C['Y']]
    assert len(xt) == 25 and len(Y) == 25 and all(len(row) == 25 for row in Y)
    print('1. Decomposition entries of orbits 6 and 9 follow from the other eleven:', check_invisible())
    box, Xd, extra, st, worst = krawczyk(xt, r, Y, cfg)
    print(f'2. Krawczyk: K(box) lies within {worst / ONE:.1e} of the point, inside the radius {float(r):.0e},')
    print('   so F = 0 has exactly one solution x* in the box')
    e = box[0]
    assert e.pos() and (1 - e).pos(), '0 < e < 1'
    assert Xd[8].v.pos() and st['uu'].v.pos() and st['ww'].v.pos(), 's, G(u,u), G(w,w) > 0'
    for k, c in enumerate(extra): assert c.v.nonzero(), f'coefficient of the implied coordinate, orbit {k + 1}'
    al, cr, ci, dr, di = (Xd[k].v for k in range(1, 6))
    HR = [[al, cr, dr], [cr, I.of(1), cr], [dr, cr, al]]; HI = [[I(0), ci, di], [-ci, I(0), ci], [-di, -ci, I(0)]]
    A = [[HR[i][j] for j in range(3)] + [-HI[i][j] for j in range(3)] for i in range(3)] + \
        [[HI[i][j] for j in range(3)] + [HR[i][j] for j in range(3)] for i in range(3)]
    for c in range(6):
        assert A[c][c].pos(), 'H is not positive definite'
        for rr in range(c + 1, 6):
            q = A[rr][c] / A[c][c]; A[rr] = [a - q * b for a, b in zip(A[rr], A[c])]
    print('3. On the whole box: 0 < e < 1; H is positive definite; s, G(u,u), G(w,w) > 0; the three implied')
    print('   coordinates have nonzero coefficients')
    lo, hi = Fr(e.lo, ONE), Fr(e.hi, ONE)
    print(f'4. e* lies in an interval of width {float(hi - lo):.1e} around {C["x_decimal"][0][:42]}')
    print('Hence: rho_e is detected by filtered realignment for 0 <= e < e*, and separable for e >= e*.')
    print('All checks passed.')


if __name__ == '__main__':
    main()
