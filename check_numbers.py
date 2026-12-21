#!/usr/bin/env python3
"""Numerical checks behind the numbers quoted in N12.tex.

Run from the project root with Python 3.9+ and numpy:

    python3 -B check_numbers.py

Every check prints one line. A failed check stops the script with an AssertionError.
The Lean files prove the statements; this script recomputes the quoted values.
"""
import itertools
import math
from fractions import Fraction

import numpy as np

TOL = 1e-12


def ok(msg):
    print(f"  ok  {msg}")


# ---------------------------------------------------------------------------
# Conventions (as in the Lean files)
#   bipartite index (i, j) <-> row i*n + j
#   realignment  R(M)[(i,i'),(j,j')] = M[(i,j),(i',j')]
#   partial transpose on Bob  M^G[(i,j),(i',j')] = M[(i,j'),(i',j)]
# ---------------------------------------------------------------------------

def realign(M, m, n):
    return M.reshape(m, n, m, n).transpose(0, 2, 1, 3).reshape(m * m, n * n)


def pt_bob(M, m, n):
    return M.reshape(m, n, m, n).transpose(0, 3, 2, 1).reshape(m * n, m * n)


def ccnr(M, m, n):
    return np.linalg.svd(realign(M, m, n), compute_uv=False).sum()


def ket(i, j, n=3):
    v = np.zeros(3 * n)
    v[n * i + j] = 1
    return v


# ---------------------------------------------------------------------------
# 1. The two-qutrit family rho_t = (1 + t*Omega)/(9 + 21 t)
# ---------------------------------------------------------------------------
print("1. Two-qutrit family (Section 6)")
delta = sum(ket(i, i) for i in range(3))
Omega = 2 * np.outer(delta, delta)
for i in range(3):
    a, b = ket(i, (i + 1) % 3), ket((i + 1) % 3, i)
    Omega += 4 * np.outer(a, a) + np.outer(b, b)
Omega = Omega.astype(int)
assert np.trace(Omega) == 21
ok("tr Omega = 21")

ev = sorted(np.round(np.linalg.eigvalsh(Omega), 10))
assert np.allclose(ev, [0, 0, 1, 1, 1, 4, 4, 4, 6])
ok("spectrum of Omega = {0,0,1,1,1,4,4,4,6}")

crossed = sum(2 * np.outer(ket(i, i), ket(i, i)) for i in range(3))
for i in range(3):
    u = 2 * ket(i, (i + 1) % 3) + ket((i + 1) % 3, i)
    crossed = crossed + np.outer(u, u)
assert np.array_equal(pt_bob(Omega, 3, 3), crossed.astype(int))
ok("Omega^Gamma = sum_i (2|ii><ii| + |u_i><u_i|), u_i = 2|i,i+1> + |i+1,i>")
ev = sorted(np.round(np.linalg.eigvalsh(crossed), 10))
assert np.allclose(ev, [0, 0, 0, 2, 2, 2, 5, 5, 5])
ok("spectrum of Omega^Gamma = {0,0,0,2,2,2,5,5,5}")

# Horodecki alpha-family at alpha = 4
psi = delta / math.sqrt(3)
sp = sum(np.outer(ket(i, (i + 1) % 3), ket(i, (i + 1) % 3)) for i in range(3)) / 3
sm = sum(np.outer(ket((i + 1) % 3, i), ket((i + 1) % 3, i)) for i in range(3)) / 3


def horodecki(alpha):
    return 2 / 7 * np.outer(psi, psi) + alpha / 7 * sp + (5 - alpha) / 7 * sm


assert np.allclose(Omega / 21, horodecki(4))
ok("Omega/21 = sigma_4 (Horodecki, Horodecki and Horodecki 1999, alpha = 4)")


def rho(t):
    return (np.eye(9) + t * Omega) / (9 + 21 * t)


# the witness W: permutation of index pairs, cycling the three pairs (i,i)
def gamma(a):
    a1, a2 = a
    return ((a1 + 1) % 3, (a2 + 1) % 3) if a1 == a2 else a


pairs = list(itertools.product(range(3), range(3)))
W = np.zeros((9, 9), dtype=int)
for a in pairs:
    b = gamma(a)
    W[3 * a[0] + a[1], 3 * b[0] + b[1]] = 1
assert np.array_equal(W @ W.T, np.eye(9, dtype=int))
ok("W is a permutation matrix, so ||W||_op = 1")


def score(M, T, m, n):
    return np.sum(T * realign(M, m, n))  # bilinear pairing, no conjugation


s_omega = score(Omega, W, 3, 3)
s_one = score(np.eye(9, dtype=int), W, 3, 3)
assert s_omega == 24 and s_one == 3
ok("<W, R(Omega)> = 24 and <W, R(1)> = 3, so <W, R(rho_t)> = (3+24t)/(9+21t)")
for t in [Fraction(0), Fraction(1), Fraction(2), Fraction(3), Fraction(10)]:
    val = (3 + 24 * t) / (9 + 21 * t)
    assert (val > 1) == (t > 2)
ok("(3+24t)/(9+21t) > 1 exactly when t > 2; at t = 3 it is 75/72 = 25/24")
assert Fraction(3 + 24 * 3, 9 + 21 * 3) == Fraction(25, 24)

for t in [0.0, 0.5, 2.0, 3.0, 50.0]:
    lo = np.linalg.eigvalsh(rho(t)).min()
    lo_pt = np.linalg.eigvalsh(pt_bob(rho(t), 3, 3)).min()
    assert abs(lo - 1 / (9 + 21 * t)) < TOL and abs(lo_pt - 1 / (9 + 21 * t)) < TOL
ok("min eig rho_t = min eig rho_t^Gamma = 1/(9+21t) > 0 for t >= 0 (sampled)")

v3 = ccnr(rho(3.0), 3, 3)
v2 = ccnr(rho(2.0), 3, 3)
v_inf = ccnr(Omega / 21, 3, 3)
lo, hi = 0.0, 2.0
for _ in range(200):
    mid = (lo + hi) / 2
    if ccnr(rho(mid), 3, 3) > 1:
        hi = mid
    else:
        lo = mid
t_star = hi
p_star = 21 * t_star / (9 + 21 * t_star)
print(f"      ||R(rho_2)||_1 = {v2:.5f}, ||R(rho_3)||_1 = {v3:.5f}, ||R(sigma_4)||_1 = {v_inf:.5f}")
print(f"      CCNR threshold t* = {t_star:.5f} (weight on sigma_4: p* = {p_star:.5f})")
assert 1.0538 < v3 < 1.0539 and 1.156 < v_inf < 1.157 and 1.822 < t_star < 1.823
ok("CCNR values of the family")
v_mixed = ccnr(np.eye(9) / 9, 3, 3)
assert abs(v_mixed - 1 / 3) < TOL
r7 = math.sqrt(7)
for t in np.linspace(0, 50, 201):
    assert abs(ccnr(rho(t), 3, 3) - (3 + (19 + 2 * r7) * t) / (9 + 21 * t)) < 1e-9
for q in np.linspace(0, 1, 201):
    sigma_q = (1 - q) * np.eye(9) / 9 + q * Omega / 21
    assert abs(ccnr(sigma_q, 3, 3) - (1 / 3 + (12 + 2 * r7) / 21 * q)) < 1e-9
assert abs(t_star - (1 + r7) / 2) < 1e-9 and abs(p_star - 7 / (6 + r7)) < 1e-9
assert abs(v_inf - (19 + 2 * r7) / 21) < 1e-9
ok("||R(rho_t)||_1 = (3 + (19 + 2 sqrt7) t)/(9 + 21 t) = 1/3 + (12 + 2 sqrt7) p/21; "
   "t* = (1 + sqrt7)/2, p* = 7/(6 + sqrt7)")

# ---------------------------------------------------------------------------
# 2. The Tiles state (remark in Section 6)
# ---------------------------------------------------------------------------
print("2. Tiles bound entangled state")
e = np.eye(3)
tiles = [np.kron(e[0], e[0] - e[1]), np.kron(e[0] - e[1], e[2]), np.kron(e[2], e[1] - e[2]),
         np.kron(e[1] - e[2], e[0]), np.kron(e.sum(0), e.sum(0))]
P = sum(np.outer(z, z) / (z @ z) for z in tiles)
rho_T = (np.eye(9) - P) / 4
assert abs(np.trace(rho_T) - 1) < TOL and np.linalg.eigvalsh(rho_T).min() > -TOL
assert np.linalg.eigvalsh(pt_bob(rho_T, 3, 3)).min() > -TOL
v_tiles = ccnr(rho_T, 3, 3)
lo, hi = 0.0, 1.0
for _ in range(200):
    mid = (lo + hi) / 2
    if ccnr((1 - mid) * rho_T + mid * np.eye(9) / 9, 3, 3) > 1:
        lo = mid
    else:
        hi = mid
print(f"      ||R(rho_Tiles)||_1 = {v_tiles:.5f}; CCNR detects (1-e) rho_Tiles + e 1/9 for e < {lo:.5f}")
assert 1.087 < v_tiles < 1.088
ok("Tiles state is PPT and violates CCNR")

# ---------------------------------------------------------------------------
# 3. Sign probes read off the realignment (Section 2), exact index conventions
# ---------------------------------------------------------------------------
print("3. Sign-probe identities at |I| = |J| = 2")
rng = np.random.default_rng(12)


def settings(dim):
    out = []
    for beta in (0, 1):
        c = 1j if beta else 1
        for s in itertools.product((1, -1), repeat=dim):
            for t in itertools.product((1, -1), repeat=dim):
                out.append((c, np.array(s), np.array(t)))
    return out


m = n = 2
X, Y = settings(m), settings(n)
assert len(X) == 2 * 4 ** m
G = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
sigma = G @ G.conj().T
wx = [s + c * t for c, s, t in X]
wy = [s + c * t for c, s, t in Y]
born = np.array([[np.vdot(np.kron(a, b), sigma @ np.kron(a, b)).real for b in wy] for a in wx])
assert abs(born.mean() - 4 * np.trace(sigma).real) < 1e-9
ok("average of tr(sigma (P_x (x) P_y)) over all settings = 4 tr sigma")


def feature(x, i, j):
    c, s, t = x
    return c * s[i] * t[j]


dec = np.zeros((m * m, n * n), dtype=complex)
for a1, a2, b1, b2 in itertools.product(range(m), range(m), range(n), range(n)):
    fx = np.array([feature(x, a2, a1) for x in X])
    fy = np.array([feature(y, b2, b1) for y in Y])
    dec[m * a1 + a2, n * b1 + b2] = (fx[:, None] * fy[None, :] * born).mean()
assert np.allclose(dec, realign(sigma, m, n), atol=1e-9)
ok("decoding the table with the features gives R(sigma) entrywise")

# ---------------------------------------------------------------------------
# 4. Dimension-free moment bound (Section 3): E|<a, chi_x>|^{2r} <= L_r^2 ||a||^{2r}
# ---------------------------------------------------------------------------
print("4. Moment bound with L_r = (2r)!/r!")


def L(r):
    out = 1
    for j in range(r):
        out *= 2 * (2 * j + 1)
    return out


assert [L(r) for r in range(4)] == [1, 2, 12, 120]
assert all(L(r) == math.factorial(2 * r) // math.factorial(r) for r in range(12))
ok("L_r from the recursion equals (2r)!/r!")
X3 = settings(3)
for trial in range(20):
    a = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    a /= np.linalg.norm(a)
    vals = np.array([abs(sum(a[i, j] * feature(x, i, j) for i in range(3) for j in range(3))) for x in X3])
    for r in range(1, 5):
        assert (vals ** (2 * r)).mean() <= L(r) ** 2 + 1e-9
ok("moment bound holds for 20 random unit a at |I| = 3, r = 1..4")

# ---------------------------------------------------------------------------
# 5. Copy numbers certified by the inequalities of the proof (Section 4.4)
# ---------------------------------------------------------------------------
print("5. Copy numbers implied by the proof's inequalities")


def logL(r):  # log of L_r = (2r)!/r!
    return math.lgamma(2 * r + 1) - math.lgamma(r + 1)


def copies_from_recipe(v, u):
    """Least k reached by the choices in the proof of Lemma 4.1, best beta on a grid."""
    best = None
    for i in range(1, 2000):
        beta = 1 + (u / v - 1) * i / 2000
        r = math.floor(math.log(max(2, 2 / v)) / math.log(beta)) + 1
        base = min(2.0, u / (beta * v))
        k = math.floor(max(2 * logL(r), math.log(7)) / math.log(base)) + 1
        best = k if best is None else min(best, k)
    return best


def copies_optimal(v, u):
    """Least k for which some r >= 1, t > 0 with L_r^2/t^(2r) <= 1 make the local bound
    t^2 (4 v^k + 3 L_r^2 / t^(2r)) smaller than u^k (log scale)."""
    def ok_k(k):
        for r in range(1, 4000):
            # minimise over t: f(t) = 4 v^k t^2 + 3 L_r^2 t^(2-2r), with t >= L_r^(1/r)
            lt_min = logL(r) / r
            if r > 1:
                lt = (math.log(3 * (2 * r - 2)) + 2 * logL(r) - math.log(8) - k * math.log(v)) / (2 * r)
                lt = max(lt, lt_min)
            else:
                lt = lt_min
            f = math.log(4) + k * math.log(v) + 2 * lt
            g = math.log(3) + 2 * logL(r) + (2 - 2 * r) * lt
            local = max(f, g) + math.log1p(math.exp(min(f, g) - max(f, g)))
            if local < k * math.log(u):
                return True
        return False
    lo, hi = 1, 1
    while not ok_k(hi):
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if ok_k(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def scale(dim):  # Lean's rescaling a^2 = 1/(1 + 4|I| ||1_I||_F^2) of the identity filter
    return 1 / (1 + 4 * dim * dim)


rows = [("two-qubit maximally entangled", 2, 2.0),
        ("rho_3 with W", 3, 25 / 24),
        ("sigma_4 with W", 3, 8 / 7)]
for name, dim, g in rows:
    v = scale(dim) ** 2
    u = g * v
    print(f"      {name:31s} gap {g:.4f}: recipe k = {copies_from_recipe(v, u):>7}, "
          f"optimised k = {copies_optimal(v, u):>6}")
ok("copy numbers computed")

# ---------------------------------------------------------------------------
# 6. The 4 x 3 erasure state of Section 7
# ---------------------------------------------------------------------------
print("6. The 4 x 3 erasure state")
rho_H = rho(3.0)
assert np.allclose(rho_H, (np.eye(9) + 3 * Omega) / 72)
assert np.allclose(rho_H, np.eye(9) / 72 + 7 / 8 * horodecki(4))
ok("rho_3 = (1 + 3 Omega)/72 = (1/8) 1/9 + (7/8) sigma_4")
red_A = rho_H.reshape(3, 3, 3, 3).trace(axis1=1, axis2=3)
red_B = rho_H.reshape(3, 3, 3, 3).trace(axis1=0, axis2=2)
assert np.allclose(red_A, np.eye(3) / 3) and np.allclose(red_B, np.eye(3) / 3)
ok("both marginals of rho_3 are 1/3")
for r in [0.1, 0.5, 1.0]:
    q = 3 / (3 + r * r)
    big = np.zeros((12, 12))
    big[:3, :3] = q * np.eye(3) / 3            # flag |0> on Alice, 1/3 on Bob
    big[3:, 3:] = (1 - q) * rho_H              # Alice levels 1,2,3
    assert abs(np.trace(big) - 1) < TOL
    assert np.linalg.eigvalsh(big).min() > 0
    assert np.linalg.eigvalsh(pt_bob(big, 4, 3)).min() > 0
    Pi = np.zeros((3, 4))
    Pi[:, 1:] = np.eye(3)
    filt = np.kron(Pi, np.eye(3)) @ big @ np.kron(Pi, np.eye(3)).T
    assert np.allclose(filt, (r * r / (3 + r * r)) * rho_H)
    assert abs(score(filt, W, 3, 3) / np.trace(filt) - 25 / 24) < 1e-12
ok("rho = q |0><0| (x) 1/3 + (1-q) rho_3 is positive definite with positive definite "
   "partial transpose, and dropping the flag leaves (1-q) rho_3 with W-score ratio 25/24")
print("All checks passed.")
