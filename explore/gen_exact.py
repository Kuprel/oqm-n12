"""Certificate for check_tiles.py: solve its square system at high precision, starting from the earlier
solutions (tiles_mp_solution.txt: threshold and decomposition; tiles_filter_mp.txt: optimal filter; tau_prime.npy:
the hidden linear map in double precision), then write the point, radius and preconditioner."""
import sys, json
sys.path.insert(0, '..')
import numpy as np
import mpmath as mp
from fractions import Fraction as Fr
import check_tiles as C
mp.mp.dps = 170
sol = [mp.mpf(s) for s in open('tiles_mp_solution.txt').read().split()]
hp = [mp.mpf(s) for s in open('tiles_filter_mp.txt').read().split()]
f = lambda v: float(v)
# ---- initial guess in double precision ----
x0 = [f(sol[0])] + [f(v) for v in hp] + [0.0, 0.0, 1.0]
st = C.structure(x0, dict(w_basis=(0, 1, 2), J_sign=1))
G = np.array(st['G'], dtype=float); u = np.array(st['u'], dtype=float); ell = np.array(st['ell'], dtype=float)
S = np.diag([1, 1, 1, np.sqrt(2), np.sqrt(2), np.sqrt(2)])
O = np.linalg.solve(S, np.load('tau_prime.npy') @ S)
O *= np.sqrt(np.trace(G) / np.trace(O.T @ G @ O))
if np.linalg.norm(O @ u - u) > np.linalg.norm(O @ u + u): O = -O
print('isometry error', np.abs(O.T @ G @ O - G).max(), ' |Ou - u|', np.linalg.norm(O @ u - u))
EP = np.array(C.EPLUS, dtype=float).T
OP = np.linalg.lstsq(EP, O @ EP, rcond=None)[0]
wv, V = np.linalg.eig(OP); L = V[:, np.abs(wv - 1) < 1e-6].real          # +1 eigenspace in E+ coordinates
beta = np.linalg.lstsq(EP, u, rcond=None)[0]
# w in L, G-orthogonal to u
Lv = EP @ L; c = np.linalg.lstsq(Lv, u, rcond=None)[0]
other = Lv @ np.array([-c[1], c[0]]); w = other - (u @ G @ other) / (u @ G @ u) * u
alpha = np.linalg.lstsq(EP, w, rcond=None)[0]
best = None
for d in range(4):                       # drop EPLUS[d] by adding a multiple of u, then normalise one coefficient
    if abs(beta[d]) < 0.1: continue
    n = alpha - alpha[d] / beta[d] * beta
    rest = [k for k in range(4) if k != d]
    a_ = max(rest, key=lambda k: abs(n[k])); bc = [k for k in rest if k != a_]
    score = abs(n[a_]) / np.linalg.norm(n)
    if best is None or score > best[0]: best = (score, (a_, bc[0], bc[1]), n[bc[0]] / n[a_], n[bc[1]] / n[a_])
_, wb, t1, t2 = best
print('w basis', wb, 't1, t2', t1, t2)
gm = np.array([[C.F5 @ G @ C.F5, C.F5 @ G @ C.F6], [C.F6 @ G @ C.F5, C.F6 @ G @ C.F6]]) if False else None
F5, F6 = np.array(C.F5, float), np.array(C.F6, float)
detg = (F5 @ G @ F5) * (F6 @ G @ F6) - (F5 @ G @ F6) ** 2
xs = x0[:6] + [t1, t2, np.sqrt(detg)]
for sig in (1, -1):
    st2 = C.structure(xs, dict(w_basis=wb, J_sign=sig))
    print('J sign', sig, 'error', np.abs(np.array(st2['O'](list(F5)), float) - O @ F5).max(),
          ' full O error', max(np.abs(np.array(st2['O'](list(col)), float) - O @ col).max() for col in np.eye(6)))
sig = min((1, -1), key=lambda sg: np.abs(np.array(C.structure(xs, dict(w_basis=wb, J_sign=sg))['O'](list(F5)), float) - O @ F5).max())
cfg = dict(w_basis=list(wb), J_sign=sig, drop=[0, 0, 0])
# ---- unknowns in high precision ----
q = lambda a, PR: sum(a[i] * PR[i][j] * a[j] for i in range(3) for j in range(3))
x = [sol[0]] + hp + [mp.mpf(t1), mp.mpf(t2), mp.sqrt(mp.mpf(detg))]
a1 = [1, sol[1], sol[2]]; b1 = sol[3:6]; a2 = [sol[6], 1, sol[6]]; b2 = [sol[7], sol[8], sol[7]]
a3 = [1, sol[9], sol[10]]; b3 = sol[11:14]
stm = C.structure(x + [0] * 16, cfg)
lam = [sum(stm['ell'][m] * C.nu(a)[m] for m in range(6)) / sum(stm['ell'][m] * C.nu(b)[m] for m in range(6))
       for a, b in ((a1, b1), (a2, b2), (a3, b3))]
x += [sol[1], sol[2]] + list(b1) + [lam[0], sol[6], sol[7], sol[8], lam[1], sol[9], sol[10]] + list(b3) + [lam[2]]
assert len(x) == 25
# choose dropped coordinates: largest coefficient of the implied coordinate
_, extra_all, _ = None, None, None
for k in range(3):
    best_d, best_v = 0, -1
    nco = 4 if k == 1 else 6
    for d0 in range(nco):
        cfg['drop'][k] = d0
        _, ex, _ = C.F(x, cfg, with_extra=True)
        if abs(ex[k]) > best_v: best_d, best_v = d0, abs(ex[k])
    cfg['drop'][k] = best_d
print('config', cfg)
def FJ(x):
    xd = [C.D(x[k], [mp.mpf(int(j == k)) for j in range(25)]) for k in range(25)]
    eqs = C.F(xd, cfg)
    return mp.matrix([e.v for e in eqs]), mp.matrix([[e.g[j] for j in range(25)] for e in eqs])
for it in range(12):
    Fv, J = FJ(x)
    res = mp.norm(Fv, mp.inf)
    print(f'Newton {it}: |F| = {mp.nstr(res, 5)}', flush=True)
    if res < mp.mpf(10) ** -160: break
    dx = mp.lu_solve(J, -Fv); x = [x[k] + dx[k] for k in range(25)]
sv = mp.svd_r(J, compute_uv=False)
print('Jacobian singular values: largest', mp.nstr(max(sv), 5), 'smallest', mp.nstr(min(sv), 5))
print('e* from the new system:', mp.nstr(x[0], 75))
print('e* from the old system:', mp.nstr(sol[0], 75))
print('difference', mp.nstr(x[0] - sol[0], 5))
Y = mp.inverse(J)
dec = lambda v, nd: str(Fr(mp.nstr(v, nd, min_fixed=-mp.inf, max_fixed=mp.inf, strip_zeros=False)) if False else Fr(mp.nstr(v, nd)))
def rat(v, nd):
    s = mp.nstr(v, nd); fr = Fr(s) if 'e' not in s else Fr(mp.nstr(v, nd, min_fixed=-10**6, max_fixed=10**6))
    return f'{fr.numerator}/{fr.denominator}' if fr.denominator != 1 else str(fr.numerator)
cert = dict(config=cfg, x=[rat(v, 150) for v in x], x_decimal=[mp.nstr(v, 60) for v in x],
            radius='1/' + str(10 ** 60), Y=[[rat(Y[i, j], 40) for j in range(25)] for i in range(25)],
            note='Noisy Tiles exact threshold; generated by explore/gen_exact.py; checked by check_tiles.py')
json.dump(cert, open('../output/tiles_certificate.json', 'w'), indent=0)
mp.mp.dps = 80; open('tiles_exact_solution.txt', 'w').write('\n'.join(mp.nstr(v, 75) for v in x) + '\n')
print('written')
