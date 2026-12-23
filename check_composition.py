#!/usr/bin/env python3
"""Numerical checks for Section 9.1 of N12.tex. Needs numpy. Usage: python3 -B check_composition.py

1. Every step of the proof of Theorem 9.1 on random pairs of PPT operators, with NPT pairs as a control.
2. The state on C^10 x C^10 of openai/math (Apache-2.0), lean/ComparatorChallenges/DimensionTenPair.lean:
   both maps are PPT, the state is their composition, and it is entangled by the range argument:
   20 product vectors v_k x v_k lie in its kernel, and every 10 of the v_k are linearly independent.
   So no nonzero product vector is orthogonal to all 20, which is the hypothesis of Huff's Corollary 16 (Proposition 9.9).
3. Random local filters on that state never exceed the realignment bound.
4. The version for undistillable pairs (Remark 9.3): Werner operators 1 - a F, NPT but one-copy undistillable at a = 1/2,
   satisfy X <= 1 x tr_K X after every random filter; at a = 0.51 (distillable) a qubit filter breaks it.
Floating point throughout: evidence, not proof."""
import itertools
import numpy as np
rng = np.random.default_rng(1)
gauss = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
nuc = lambda M: np.linalg.svd(M, compute_uv=False).sum()
mineig = lambda M: np.linalg.eigvalsh((M + M.conj().T) / 2).min()
def power(M, p):
    w, v = np.linalg.eigh(M); return (v * np.maximum(w, 0) ** p) @ v.conj().T
def turn(X, k, e): return X.reshape(k, e, k, e).transpose(2, 1, 0, 3).reshape(k * e, k * e)
def marg(X, k, e): return np.einsum('kekf->ef', X.reshape(k, e, k, e))
def wide(X, k, e): return X.reshape(k, e, k, e).transpose(0, 2, 1, 3).reshape(k * k, e * e)
def act(g, X, k): G = np.kron(np.eye(k), g); return G @ X @ G.conj().T

def ppt(k, e):
    g = gauss(k * e, rng.integers(1, k * e + 1)); X = g @ g.conj().T
    return X + max(0, -mineig(turn(X, k, e))) * np.eye(k * e)

low = dict(marginal=9., bound=9.); gauge = 0; control = 0
for _ in range(1500):
    k, l, e = rng.integers(2, 5, 3); X, Y = ppt(k, e), ppt(l, e)
    S, Q = marg(X, k, e), marg(Y, l, e).T; tr = np.trace(S @ Q).real
    r, ri = power(S, .5), power(S, -.5); g = power(ri @ power(r @ Q @ r, .5) @ ri, .5); h = np.linalg.inv(g).T
    X1, Y1 = act(g, X, k), act(h, Y, l); S1, T1 = marg(X1, k, e), marg(Y1, l, e)
    gauge = max(gauge, abs(S1 - T1.T).max() / abs(S1).max(), abs(wide(X1, k, e) @ wide(Y1, l, e).T - wide(X, k, e) @ wide(Y, l, e).T).max() / abs(X).max() / abs(Y).max())
    low['marginal'] = min(low['marginal'], 1 - np.linalg.norm(X1) ** 2 / np.linalg.norm(S1) ** 2, 1 - np.linalg.norm(Y1) ** 2 / np.linalg.norm(T1) ** 2)
    low['bound'] = min(low['bound'], 1 - nuc(wide(X, k, e) @ wide(Y, l, e).T) / tr)
    u, v = gauss(k * e, 1), gauss(l * e, 1); U, V = u @ u.conj().T, v @ v.conj().T
    control = max(control, nuc(wide(U, k, e) @ wide(V, l, e).T) / np.trace(marg(U, k, e) @ marg(V, l, e).T).real)
print(f'1. smallest slack: marginal {low["marginal"]:.4f}, final bound {low["bound"]:.4f}; gauge error {gauge:.1e}; NPT control reaches ratio {control:.2f}')
assert min(low.values()) > 0 and gauge < 1e-6 and control > 1

B = np.array([[[6,0,0,0],[0,6,0,0],[0,0,6,0],[0,0,0,6],[0,0,0,0],[0,0,0,0]],
  [[-12,0,0,0],[0,-6,0,0],[0,0,6,0],[0,0,0,12],[-6,0,6,6],[-6,-6,6,0]],
  [[0,6,-2,0],[6,6,0,2],[-2,0,10,0],[0,2,0,24],[0,0,0,6],[0,-6,6,-6]],
  [[0,0,-4,-3],[0,-2,-3,-4],[-4,-3,11,6],[-3,-4,6,25],[6,6,0,0],[0,-6,6,6]]], float)
sp = [(i, j) for i in range(4) for j in range(i, 4)]; ep = list(itertools.combinations(range(4), 2)); s2 = 2 ** -.5
Sy, Ex = np.zeros((16, 10)), np.zeros((16, 6))
for a, (p, q) in enumerate(sp):
    if p == q: Sy[5 * p, a] = 1
    else: Sy[4 * p + q, a] = Sy[4 * q + p, a] = s2
for a, (p, q) in enumerate(ep): Ex[4 * p + q, a], Ex[4 * q + p, a] = s2, -s2
Hd = np.zeros((6, 6)); F6 = np.eye(10, 6)
for a, c in enumerate([1, -1, 1, 1, -1, 1]): Hd[a, 5 - a] = c
pen = np.einsum('ika,jkb->ijab', B, B)                          # pencilMap(E_ij) = B_i^T B_j
two = np.einsum('ijab,klcd->ikjlacbd', pen, pen).reshape(16, 16, 16, 16)
ext = np.einsum('xi,yj,xyuv,up,vq->ijpq', Sy, Sy, two, Ex, Ex)  # exteriorMap(E_ij), 10 x 10 -> 6 x 6
one = np.einsum('jipq,ep,fq->ijef', ext, F6, F6)                # phiOne(E_ij) = F6 ext(E_ji) F6^T
comp = np.einsum('ap,ijqp,bq->ijab', Hd, ext, Hd)               # complementaryMap(E_ij)
two_ = np.einsum('klpq,ep,fq->efkl', comp, F6, F6)              # phiTwo(E_ef)_kl
Z = np.einsum('ijef,efkl->ikjl', one, two_).reshape(100, 100); Z /= np.trace(Z)
for name, C in (('phiOne', one), ('phiTwo', two_)):
    M = C.transpose(0, 2, 1, 3).reshape(100, 100); M = M / np.trace(M)
    print(f'2. {name}: min eigenvalue {mineig(M):.1e}, of the partial transpose {mineig(turn(M, 10, 10)):.1e}')
    assert mineig(M) > -1e-12 and mineig(turn(M, 10, 10)) > -1e-12
pts = []                                                        # rank(sum x_i B_i) < 4: solve (sum x_i B_i) y = 0
while len(pts) < 20:
    z = gauss(8)
    for _ in range(60):
        x, y = z[:4], z[4:]; J = np.zeros((8, 8), complex)
        J[:6, :4], J[:6, 4:] = np.einsum('ika,a->ki', B, y), np.einsum('ika,i->ka', B, x)
        J[6, :4], J[7, 4:] = x.conj(), y.conj()
        f = np.concatenate([np.einsum('ika,i,a->k', B, x, y), [np.vdot(x, x) - 1, np.vdot(y, y) - 1]])
        z = z - np.linalg.solve(J, f); z[:4] /= np.linalg.norm(z[:4]); z[4:] /= np.linalg.norm(z[4:])
    x = z[:4]
    if np.linalg.svd(np.einsum('ika,i->ka', B, x), compute_uv=False)[-1] < 1e-11 and all(abs(np.vdot(x, w)) < 1 - 1e-8 for w in pts): pts.append(x)
V = np.array([Sy.T @ np.kron(x, x) for x in pts]); V /= np.linalg.norm(V, axis=1)[:, None]
res = max(np.linalg.norm(Z @ np.kron(v, v)) for v in V)
dets = np.concatenate([abs(np.linalg.det(V[np.array(c)])) for c in itertools.batched(itertools.combinations(range(20), 10), 20000)]) if hasattr(itertools, 'batched') else \
    np.array([abs(np.linalg.det(V[np.array(b)])).min() for b in np.array_split(np.array(list(itertools.combinations(range(20), 10))), 20)])
print(f'2. 20 kernel vectors: residual {res:.1e} (largest eigenvalue {np.linalg.eigvalsh(Z).max():.2f}); smallest of the 184756 minors {dets.min():.1e}')
assert res < 1e-10 and dets.min() > 1e-13

best = 0
for _ in range(400):
    r = rng.integers(2, 7); A, C = gauss(r, 10), gauss(r, 10); W = np.kron(A, C); s = W @ Z @ W.conj().T
    best = max(best, nuc(wide(s, r, r)) / np.trace(s).real)
print(f'3. largest ratio over 400 random filters: {best:.4f}'); assert best < 1

F3 = np.eye(9)[[3 * j + i for i in range(3) for j in range(3)]]
def slack(a, A, g):
    G = np.kron(A, g); X = G @ (np.eye(9) - a * F3) @ G.conj().T; k, e = A.shape[0], g.shape[0]
    return mineig(np.kron(np.eye(k), marg(X, k, e)) - X) / np.trace(X).real
low = min(slack(.5, gauss(rng.integers(1, 5), 3), gauss(3, 3)) for _ in range(4000)); cube = slack(.5, np.eye(2, 3), np.eye(2, 3)); ctl = slack(.51, np.eye(2, 3), np.eye(2, 3))
print(f'4. X <= 1 x marginal at a = 1/2: smallest eigenvalue {low:.1e}, qubit filter {cube:.1e}; control at a = 0.51: {ctl:.1e}'); assert low > -1e-9 and cube > -1e-9 and ctl < 0
print('All checks passed.')
