"""Numerical checks for Section 9.2 of N12.tex. Needs numpy and scipy. Parts (no argument = all):
    python3 -B check_two_copies.py identities | lemma | attack | pieces | margin
Every quantity is computed from its definition, not from the formulas used in the proof."""
import itertools
import sys
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(3)
nuc = lambda X: np.linalg.svd(X, compute_uv=False).sum()


def cg(*s):
    return rng.normal(size=s) + 1j * rng.normal(size=s)


def excess(Xs):
    """||sum X (x) conj X||_1 - sum |X|^2, i.e. ||R(sigma)||_1 - tr sigma for sigma = sum |X><X|."""
    return nuc(sum(np.kron(X, X.conj()) for X in Xs)) - sum(np.linalg.norm(X) ** 2 for X in Xs)


def E(d, i, j):
    M = np.zeros((d, d)); M[i, j] = 1
    return M


def J(d, i, j):
    return E(d, i, j) - E(d, j, i)


def wedge(d):
    """Orthonormal basis of Lambda^2 C^d inside C^d (x) C^d, as d x d matrices."""
    return [J(d, i, j) / 2 ** .5 for i, j in itertools.combinations(range(d), 2)]


def sym(d):
    return [E(d, i, i) for i in range(d)] + [(E(d, i, j) + E(d, j, i)) / 2 ** .5 for i, j in itertools.combinations(range(d), 2)]


def lift(A, S1, S2, d1, d2):
    """Columns (A (x) A) v for v = s1 (x) s2, s1 on the two copies of C^d1 and s2 on those of C^d2."""
    cols = []
    for s1 in S1:
        for s2 in S2:
            v = np.einsum('ac,bd->abcd', s1, s2).reshape(d1 * d2, d1 * d2)   # v[(a,b),(c,d)]
            cols.append((A @ v @ A.T).ravel())
    return np.array(cols).T


def sq(M):
    return np.linalg.norm(M) ** 2


def pair_filters(r, s, n):
    A, B, k = cg(r, n), cg(s, n), rng.integers(5)
    if k == 1:
        e = 10 ** rng.uniform(-3, 0); A, B = np.outer(cg(r), cg(n)) + e * A, np.outer(cg(s), cg(n)) + e * B
    if k == 2:
        A = A * np.exp(-rng.exponential(1.5) * rng.permutation(n)); B = B * np.exp(-rng.exponential(1.5) * rng.permutation(n))
    if k == 3 and r == s:
        B = A.conj() + 10 ** rng.uniform(-2, 0) * B
    if k == 4:
        A = np.outer(cg(r), cg(n)) + 1e-2 * A
    return A / np.linalg.norm(A), B / np.linalg.norm(B)


def lemma_slack(A, B, d):
    """Lemma 9.6 on C^2 (x) C^d: 2 sqrt(U U') - 2 sum_{k<l} r(kl) - excess(J (x) 1). Must be >= 0."""
    j = J(2, 0, 1)
    ex = excess([A @ np.kron(j, E(d, k, l)) @ B.T for k in range(d) for l in range(d)])
    U = sq(lift(A, wedge(2), sym(d), 2, d)); U1 = sq(lift(B, wedge(2), sym(d), 2, d))
    s = sym(2); S2J = np.array([[np.sum(x * (j @ y @ j.T)) for y in s] for x in s])
    r = sum(nuc(lift(A, s, [w], 2, d) @ S2J @ lift(B, s, [w], 2, d).T) for w in wedge(d))
    return 2 * np.sqrt(U * U1) - 2 * r - ex


def say(ok, text):
    print(('  ok  ' if ok else 'FAIL  ') + text, flush=True)
    return ok


def identities():
    ok = True
    for d1, d2 in ((2, 3), (3, 3), (4, 2)):
        n = d1 * d2; I = np.eye(n * n).reshape([d1, d2, d1, d2] * 2)
        F1 = I.transpose(2, 1, 0, 3, 4, 5, 6, 7).reshape(n * n, -1); F2 = I.transpose(0, 3, 2, 1, 4, 5, 6, 7).reshape(n * n, -1)
        vec = lambda M: M.ravel()
        P1 = [E(d1, i, j) for i in range(d1) for j in range(d1)]; P2 = [E(d2, i, j) for i in range(d2) for j in range(d2)]
        R1 = [J(d1, i, j) for i, j in itertools.combinations(range(d1), 2)]; R2 = [J(d2, i, j) for i, j in itertools.combinations(range(d2), 2)]
        N = sum(np.outer(vec(np.kron(x, y)), vec(np.kron(x, y))) for x in P1 + R1 for y in P2 + R2)
        o = np.eye(n * n)
        ok &= np.allclose(N, 4 * (o - F1 / 2) @ (o - F2 / 2))
        for x in R1[:2]:
            for y in R2[:2]:
                A, B = pair_filters(4, 5, n)
                X = A @ np.kron(x, y) @ B.T; sv = np.linalg.svd(X, compute_uv=False)
                ok &= abs(excess([X]) - (sv.sum() ** 2 - (sv ** 2).sum())) < 1e-10
    return say(ok, '4(1-F1/2)(1-F2/2) = sum over the four pieces; excess of one vector = 2 sum_{p<q} s_p s_q')


def lemma():
    w = np.inf
    for _ in range(2500):
        d = int(rng.integers(1, 5)); r, s = rng.integers(1, 7, size=2)
        A, B = pair_filters(r, s, 2 * d); w = min(w, lemma_slack(A, B, d))
    return say(w > -1e-11, f'Lemma 9.6, 2500 random filters, d = 1..4: smallest slack {w:.1e}')


def attack():
    """Try to break Lemma 9.6 by direct minimisation of the slack."""
    ok = True
    for d, r in ((2, 2), (2, 3), (3, 3), (2, 4)):
        def f(z):
            z = z.reshape(4, r, 2 * d); A, B = z[0] + 1j * z[1], z[2] + 1j * z[3]
            return lemma_slack(A / np.linalg.norm(A), B / np.linalg.norm(B), d)
        m = min(minimize(f, rng.normal(size=8 * r * d), method='L-BFGS-B', options=dict(maxiter=25)).fun for _ in range(3))
        ok &= say(m > -1e-9, f'Lemma 9.6 attacked by minimisation, d = {d}, outputs {r}: smallest slack {m:.1e}')
    return ok


def pieces():
    w = dict(TT=np.inf, RT=np.inf, RR=np.inf, total=np.inf, sumRT=np.inf)
    for _ in range(250):
        d1, d2 = (int(x) for x in rng.integers(2, 4, size=2)); n = d1 * d2; r, s = rng.integers(1, 6, size=2)
        A, B = pair_filters(r, s, n)
        X = lambda x, y: A @ np.kron(x, y) @ B.T
        T1 = [E(d1, i, j) for i in range(d1) for j in range(d1)]; T2 = [E(d2, i, j) for i in range(d2) for j in range(d2)]
        R1 = [J(d1, i, j) for i, j in itertools.combinations(range(d1), 2)]; R2 = [J(d2, i, j) for i, j in itertools.combinations(range(d2), 2)]
        u, v = sq(lift(A, wedge(d1), sym(d2), d1, d2)), sq(lift(A, sym(d1), wedge(d2), d1, d2))
        u1, v1 = sq(lift(B, wedge(d1), sym(d2), d1, d2)), sq(lift(B, sym(d1), wedge(d2), d1, d2))
        TT = excess([X(x, y) for x in T1 for y in T2])
        RT = [excess([X(x, y) for y in T2]) for x in R1]; TR = [excess([X(x, y) for x in T1]) for y in R2]
        RR = [[excess([X(x, y)]) for y in R2] for x in R1]
        S1, S2 = sym(d1), sym(d2)
        form = lambda S, j: np.array([[np.sum(a * (j @ b @ j.T)) for b in S] for a in S])
        r1 = [[nuc(lift(A, [a], S2, d1, d2) @ form(S2, y) @ lift(B, [a], S2, d1, d2).T) for y in R2] for a in wedge(d1)]
        r2 = [[nuc(lift(A, S1, [b], d1, d2) @ form(S1, x) @ lift(B, S1, [b], d1, d2).T) for b in wedge(d2)] for x in R1]
        w['TT'] = min(w['TT'], -2 * np.sqrt((u + v) * (u1 + v1)) - TT)
        for i, a in enumerate(wedge(d1)):
            U, U1 = sq(lift(A, [a], S2, d1, d2)), sq(lift(B, [a], S2, d1, d2))
            w['RT'] = min(w['RT'], 2 * np.sqrt(U * U1) - 2 * sum(r2[i]) - RT[i])
            for k in range(len(R2)):
                w['RR'] = min(w['RR'], 2 * r1[i][k] + 2 * r2[i][k] - RR[i][k])
        both = excess([X(x, y) for x in R1 for y in T2] + [X(x, y) for x in T1 for y in R2])
        w['sumRT'] = min(w['sumRT'], 2 * np.sqrt(u * u1) + 2 * np.sqrt(v * v1) - both)
        w['total'] = min(w['total'], -(TT + sum(RT) + sum(TR) + sum(map(sum, RR))))
    ok = True
    for k, t in (('TT', 'piece 1: excess <= -2 sqrt((u+v)(u\'+v\'))'), ('RT', 'piece J_ij (x) 1: Lemma 9.6 inside C^d1 (x) C^d2'),
                 ('RR', 'piece J_ij (x) J_kl: excess <= 2 r1 + 2 r2'), ('sumRT', '(1-F1)+(1-F2): excess <= 2 sqrt(uu\') + 2 sqrt(vv\')'),
                 ('total', 'sum of all exact excesses <= 0')):
        ok &= say(w[k] > -1e-11, f'{t}: smallest slack {w[k]:.1e}')
    return ok


def margin():
    """Theorem 9.4 directly: tr - ||R||_1 >= (1-min)(1-2 max) D for parameters alpha, beta, d = 2, 3, and sharpness."""
    w = np.inf
    for t in range(1500):
        d = int(rng.integers(2, 4)); n = d * d; r, s = rng.integers(1, 6, size=2); al, be = rng.uniform(0, .5, size=2)
        if t % 3 == 0: be = al
        A, B = pair_filters(r, s, n)
        w = min(w, gap2(A, B, d, al, be) - (1 - min(al, be)) * (1 - 2 * max(al, be)) * D(A, B))
    ok = say(w > -1e-11, f'Theorem 9.4, 1500 random filters, alpha and beta in [0, 1/2]: smallest slack {w:.1e}')
    A = np.kron(np.eye(1, 3), np.eye(2, 3)); dev = max(abs(gap2(A, A, 3, al, be) - (1 - al) * (1 - 2 * be) * D(A, A)) for al, be in ((0, 0), (.2, .2), (.1, 1 / 3), (.45, .45), (.2, .5), (.5, .5)))
    return ok & say(dev < 1e-12, f'equality for A = B = <0| (x) (qubit projection): largest deviation {dev:.1e}')


def D(A, B):
    P, Q = A.conj().T @ A, B.conj().T @ B
    return (np.trace(P) * np.trace(Q)).real - np.linalg.norm(P) * np.linalg.norm(Q)


def gap2(A, B, d, al, be):
    N1, N2 = ((np.eye(d * d) - c * np.eye(d * d).reshape(d, d, d, d).transpose(1, 0, 2, 3).reshape(d * d, d * d)).reshape(d, d, d, d) for c in (al, be))
    N = np.einsum('abcd,efgh->aebfcgdh', N1, N2).reshape(d * d, d * d, d * d, d * d)
    S = np.einsum('ip,jq,pquv,ku,lv->ijkl', A, B, N, A.conj(), B.conj(), optimize=True)
    r, s = A.shape[0], B.shape[0]
    return np.einsum('ijij', S).real - nuc(S.transpose(0, 2, 1, 3).reshape(r * r, s * s))


if __name__ == '__main__':
    parts = dict(identities=identities, lemma=lemma, attack=attack, pieces=pieces, margin=margin)
    good = all([parts[p]() for p in (sys.argv[1:] or list(parts))])
    print('All checks passed.' if good else 'SOME CHECKS FAILED.')
    sys.exit(not good)
