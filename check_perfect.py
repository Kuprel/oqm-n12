"""Check Section 9.4, a theorem cited in Section 9.5, and an example for Section 9.6, without Lean. Parts 1, 3 and 4 are exact, the others use floating point."""
import itertools
import numpy as np

p, root = 7001, 1198                                            # a prime and a square root of -1 modulo p
w = [30, 30, 30, 30, 5, 1]
quad = list(itertools.combinations_with_replacement(range(3), 2))
cube = list(itertools.combinations_with_replacement(range(3), 3))

def M(x, i):
    """The pencil at x, with i the imaginary unit (complex or modulo p)."""
    x0, u, v = x[0], x[1] + i * x[2], x[1] - i * x[2]
    return [[u, x0, v, 0, 0], [v, 0, 0, u, x0], [0, u, x0, v, 0], [0, 0, u, x0, v],
            [6 * x0, v, 0, 0, u], [0, (-4 + 3 * i) * v, 0, 0, 5 * u]]
def monomials(ms, x):
    return np.array([np.prod([x[k] for k in m]) for m in ms])

# 1. the pencil: M_i^* W M_j is symmetric in i and j (small integers, exact in floating point)
pen = np.array([M(e, 1j) for e in np.eye(3)])                   # variable, row, column
gram = np.einsum('r,irs,jrt->isjt', w, pen.conj(), pen)
assert np.array_equal(gram, gram.transpose(2, 1, 0, 3)); print('1. M_i^* W M_j = M_j^* W M_i')

# 2. the two operators, their join and the fifteen kernel points, from the definitions
T = pen * np.sqrt(w)[None, :, None]
K2 = np.zeros((6, 36, 25), complex); K3 = np.zeros((10, 216, 125), complex)
for i in itertools.product(range(3), repeat=2):
    K2[quad.index(tuple(sorted(i)))] += np.einsum('ra,sb->rsab', T[i[0]], T[i[1]]).reshape(36, 25)
for i in itertools.product(range(3), repeat=3):
    K3[cube.index(tuple(sorted(i)))] += np.einsum('ra,sb,tc->rstabc', T[i[0]], T[i[1]], T[i[2]]).reshape(216, 125)
eps = np.zeros((25, 125))
for q in itertools.permutations(range(5)):
    sign = (-1) ** sum(q[a] > q[b] for a in range(5) for b in range(a + 1, 5))
    eps[q[0] * 5 + q[1], q[2] * 25 + q[3] * 5 + q[4]] = sign
R3 = K3 @ eps.T
X = np.einsum('are,brf->aebf', K2.conj(), K2, optimize=True); Y = np.einsum('are,brf->aebf', R3.conj(), R3, optimize=True)
Z = np.einsum('aebf,cedf->acbd', X, Y, optimize=True)
for name, V in (('X', X), ('Y', Y), ('Z', Z)):
    n = V.shape[0] * V.shape[1]; top = np.abs(V).max()
    low = np.linalg.eigvalsh(V.reshape(n, n) / top).min(); turned = V.transpose(2, 1, 0, 3)
    low2 = np.linalg.eigvalsh(turned.reshape(n, n) / top).min()
    print(f'2. {name} on {V.shape[0]} x {V.shape[1]}: smallest eigenvalue {low:.1e}, of the partial transpose {low2:.1e} (largest entry 1)')
    assert low > -1e-9 and low2 > -1e-9
Z = Z.reshape(60, 60); Z /= np.trace(Z).real
fifth = lambda n, i: (-5 - i) * n * n + (10 + 3 * i) * n - 3 - i
point = lambda n, v, i: [2 * v, n + v * v, i * (v * v - n)]
def null(n, v, i):
    return np.array([-(3 - i) * n**2 * v**2, 10 * n**2 * v, -n**2 * (10 - (3 - i) * n), -v**4 * (8 - 6 * i - (3 - i) * n), 2 * (4 - 3 * i) * n * v**3])
roots = [(n.real, fifth(n.real, 1j) ** 0.2 * np.exp(2j * np.pi * k / 5)) for n in np.roots([1, -23, 36, -10]) for k in range(5)]
points = [point(n, v, 1j) for n, v in roots]; worst = 0
off = max(np.linalg.norm(np.array(M(x, 1j)) @ null(n, v, 1j)) / np.linalg.norm(M(x, 1j)) / np.linalg.norm(null(n, v, 1j)) for x, (n, v) in zip(points, roots))
print(f'2. largest |M(x) xi|/(|M(x)||xi|) over the fifteen points: {off:.1e}'); assert off < 1e-12
for x in points:
    z = np.kron(monomials(quad, x), monomials(cube, x)); worst = max(worst, np.linalg.norm(Z @ z) / np.linalg.norm(z))
kernel = 60 - np.linalg.matrix_rank(Z, tol=1e-10)
print(f'2. largest |Z z|/|z| over the fifteen product vectors: {worst:.1e}; the kernel of Z has dimension {kernel}')
assert worst < 1e-12

# 3. the fifteen points modulo p
assert (root * root + 1) % p == 0 and all(p % k for k in range(2, 84))
seeds = [(n, v) for n in range(p) if (n ** 3 - 23 * n * n + 36 * n - 10) % p == 0
         for v in range(p) if (v ** 5 - fifth(n, root)) % p == 0]
print(f'3. residues modulo {p}: n = {sorted({n for n, _ in seeds})}, five values of v for each')
assert len(seeds) == 15

# 4. any six of them are independent for conics, any ten for cubics
def cut(rows):
    for k, r in enumerate(rows):
        if r[0] % p:
            return [q[1:] for q in rows[:k]] + [[(r[0] * b - q[0] * a) % p for a, b in zip(r[1:], q[1:])] for q in rows[k + 1:]]
    raise AssertionError('dependent points')
def table(ms):
    out = []
    for m in ms:
        row = []
        for n, v in seeds:
            x = [c % p for c in point(n, v, root)]; t = 1
            for k in m: t = t * x[k] % p
            row.append(t)
        out.append(row)
    return out
def leaves(n, a, b):
    if not a or not b: return 1
    assert n, 'a conic and a cubic cover the points'
    return leaves(n - 1, cut(a), [q[1:] for q in b]) + leaves(n - 1, [q[1:] for q in a], cut(b))
count = leaves(15, table(quad), table(cube)); print(f'4. every division of the points between a conic and a cubic fails; {count} cases')
assert count == 8008

# 5. the measurement in the proof of Lemma 9.10, with random frames on qubits in place of the blocks
rng = np.random.default_rng(12)
def frame():
    g = rng.normal(size=(2, 4)) + 1j * rng.normal(size=(2, 4)); h = np.linalg.pinv(g).conj().T
    size = np.sqrt(np.linalg.norm(h) / np.linalg.norm(g)); g, h = g * size, h / size
    sq = lambda z: np.einsum('iw,jw->wij', z, z.conj()) / 4
    return sq(g + h), sq(g - h)
frames = [frame() for _ in range(3)]
L = max(2, int(np.ceil(max(np.linalg.norm(a.sum(0), 2) for a, _ in frames)))); assert L <= 4
frames += [frames[k % 3] for k in range(3, L)]; one = np.eye(2)
C = [b.sum(0) / (L - 1) for _, b in frames]; D = [(L * one - a.sum(0)) / (L - 1) for a, _ in frames]
total = np.zeros((2 ** L, 2 ** L), complex); low = 0
for l in range(L):
    for word in range(4):
        E = np.zeros_like(total)
        for r in range(1, L + 1):
            for t in itertools.combinations(range(L), r):
                if t[0] != l: continue
                f = [C[k] if k in t else D[k] for k in range(L)]
                f[l] = frames[l][0][word] / L if r == 1 else frames[l][1][word] / (L - 1)
                m = np.ones((1, 1))
                for g in f: m = np.kron(m, g)
                E = E + m
        low = min(low, np.linalg.eigvalsh(E).min()); total += E
err = np.abs(total - np.eye(2 ** L)).max()
print(f'5. L = {L}: the operators add up to 1 within {err:.1e}, smallest eigenvalue {low:.1e}')
assert err < 1e-12 and low > -1e-12

# 6. every Hermitian D near a multiple of the identity is X' * (1 + Phi) with X' and its partial transpose positive
G = rng.normal(size=(60, 60)) + 1j * rng.normal(size=(60, 60)); G = G + G.conj().T
D0 = (np.eye(60) / 60 + 1e-4 * G / np.linalg.norm(G)).reshape(6, 10, 6, 10)
Phi = np.einsum('ij,kl->ijkl', np.eye(10), np.eye(10)); full = np.einsum('ik,jl->ijkl', np.eye(10), np.eye(10)) + Phi
Xp = D0 - np.einsum('aece,bd->abcd', D0, np.eye(10)) / 11
err = np.abs(np.einsum('aecf,bedf->abcd', Xp, full) - D0).max()
low = min(np.linalg.eigvalsh(V.reshape(60, 60)).min() for V in (Xp, Xp.transpose(2, 1, 0, 3)))
print(f'6. X\' * (1 + Phi) = D within {err:.1e}; smallest eigenvalue of X\' and its partial transpose {low:.1e}, about 1/660 = {1 / 660:.1e}')
assert err < 1e-15 and low > 1e-3
# 7. random rank-four PPT entangled two-qutrit states: the kernel contains six product vectors in general position (Proposition 9.12)
c = lambda *s: rng.normal(size=s)+1j*rng.normal(size=s)
def upb():
    # generic orthogonal quintuple: a_i orthogonal to a_{i+1}, b_i orthogonal to b_{i+2} (indices mod 5)
    def five(step):
        o=[(step*k)%5 for k in range(5)]; v={}; perp=lambda x,y: np.cross(x,y).conj()
        v[o[0]]=c(3); t=c(3); v[o[1]]=t-v[o[0]]*np.vdot(v[o[0]],t)/np.vdot(v[o[0]],v[o[0]])
        t=c(3); v[o[2]]=t-v[o[1]]*np.vdot(v[o[1]],t)/np.vdot(v[o[1]],v[o[1]])
        t=c(3); w=perp(v[o[0]],v[o[0]]*0+c(3)); v[o[4]]=w; v[o[3]]=perp(v[o[2]],v[o[4]])
        return [v[k]/np.linalg.norm(v[k]) for k in range(5)]
    return five(1),five(2)
def products(K):
    """product vectors a x b in the span of the five columns of K, from the eigenvalues of a determinant pencil"""
    H=np.linalg.svd(K.conj().T)[2][5:]                   # rows h with h.z = 0 on the span of K
    H4=H.reshape(4,3,3); out=[]; n=4000; a=c(n,3); b=c(n,3)      # Newton on the unit spheres, all starts at once
    for _ in range(80):
        a/=np.linalg.norm(a,axis=1)[:,None]; b/=np.linalg.norm(b,axis=1)[:,None]
        f=np.concatenate([np.einsum('kij,ni,nj->nk',H4,a,b),np.zeros((n,2))],1)
        J=np.zeros((n,6,6),complex); J[:,:4,:3]=np.einsum('kij,nj->nki',H4,b); J[:,:4,3:]=np.einsum('kij,ni->nkj',H4,a)
        J[:,4,:3]=a.conj(); J[:,5,3:]=b.conj(); d=np.linalg.solve(J+1e-300,f[:,:,None])[:,:,0]
        s=np.minimum(1,1/np.maximum(np.linalg.norm(d,axis=1),1e-300))[:,None]; a=a-s*d[:,:3]; b=b-s*d[:,3:]
    for x,y,e in zip(a,b,np.linalg.norm(d,axis=1)):
        if e<1e-12:
            z=np.kron(x,y); z/=np.linalg.norm(z)
            if all(abs(np.vdot(z,q[2]))<1-1e-7 for q in out): out.append((x/np.linalg.norm(x),y/np.linalg.norm(y),z))
    return out
least = 1
for _ in range(4):
    V = np.array([np.kron(a, b) for a, b in zip(*upb())]).T; assert np.abs(V.conj().T @ V - np.eye(5)).max() < 1e-9
    filt = np.kron(c(3, 3), c(3, 3)); r = filt @ (np.eye(9) - V @ V.conj().T) @ filt.conj().T; r /= np.trace(r).real
    val, vec = np.linalg.eigh(r); turned = r.reshape(3, 3, 3, 3).transpose(0, 3, 2, 1).reshape(9, 9)
    assert (val > 1e-12).sum() == 4 and np.linalg.eigvalsh(turned).min() > -1e-12
    P = products(vec[:, :5]); assert len(P) == 6 and max(np.linalg.norm(r @ z) for _, _, z in P) < 1e-10
    least = min([least] + [abs(np.linalg.det(np.array([P[k][s] for k in t]))) for s in (0, 1) for t in itertools.combinations(range(6), 3)])
print(f'7. four random rank-four PPT entangled states: six product vectors in each kernel, smallest determinant of three factors {least:.1e}')
assert least > 1e-9

# 8. noisy Tiles state: a pair of answers (j, j), one per tile, is rare for the state and less rare for product states. On k copies
# lose if it appears more than t times (Proposition 9.13). For product states the count dominates a binomial with the smallest probability.
e, h = np.eye(3), 2 ** -.5
tiles = [(e[0], h * (e[0] - e[1])), (e[2], h * (e[1] - e[2])), (h * (e[0] - e[1]), e[2]), (h * (e[1] - e[2]), e[0]), (e.sum(0) / 3 ** .5, e.sum(0) / 3 ** .5)]
rho = (np.eye(9) - sum(np.outer(z, z) for z in (np.kron(a, b) for a, b in tiles))) / 4
def measurement(vs):
    top = np.linalg.eigvalsh(sum(np.outer(v, v) for v in vs))[-1]
    return np.array([np.outer(v, v) / top for v in vs])
E, F = (measurement([t[s] for t in tiles]) for s in (0, 1)); rng = np.random.default_rng(1)
b = rng.normal(size=(400, 3)) + 1j * rng.normal(size=(400, 3)); b /= np.linalg.norm(b, axis=1)[:, None]
for _ in range(300):  # alternating minimization over product states
    a = np.linalg.eigh(np.einsum('sj,jkl->skl', np.einsum('sk,jkl,sl->sj', b.conj(), F, b).real, E))[1][:, :, 0]
    low, V = np.linalg.eigh(np.einsum('sj,jkl->skl', np.einsum('sk,jkl,sl->sj', a.conj(), E, a).real, F)); b = V[:, :, 0]
mu = low[:, 0].min()
def more(k, p, t):  # probability that a binomial variable exceeds t
    j = np.arange(t + 1, k + 1); g = np.cumsum(np.log(np.arange(1, k + 1))); g = np.r_[0, g]
    return np.exp(g[k] - g[j] - g[k - j] + j * np.log(p) + (k - j) * np.log1p(-p)).sum()
for s, k in ((.01, 5000), (.03, 30000)):
    noisy = (1 - s) * rho + s * np.eye(9) / 9; p = sum(np.trace(noisy @ np.kron(x, y)) for x, y in zip(E, F))
    t = int(k * np.log((1 - p) / (1 - mu)) / np.log(mu * (1 - p) / p / (1 - mu))); lose, sep = more(k, p, t), more(k, mu, t)
    print(f'8. noise {s}: {k} copies lose with probability {lose:.1e}, product states with at least {sep:.4f}'); assert lose < .01 and sep > .99

# 9. no test separates a state with error below 1/(min(m, n) + 1) (Proposition 9.14): the pinching inequality and its consequence for tests
def povm(d, n):
    v = c(n, d, d); g = v @ v.conj().transpose(0, 2, 1); val, vec = np.linalg.eigh(g.sum(0)); s = vec / val ** .5 @ vec.conj().T
    return s @ g @ s
least, room = 1, 1
for m, n in ((2, 5), (3, 3), (4, 3), (6, 2)):
    phi = np.zeros((m, n), complex); phi[range(min(m, n)), range(min(m, n))] = min(m, n) ** -.5
    for g in (phi.reshape(-1, 1), c(m * n, 1), c(m * n, 3)):
        r = g @ g.conj().T; r /= np.trace(r).real; r4 = r.reshape(m, n, m, n)
        for d, mask in ((m, np.eye(m)[:, None, :, None]), (n, np.eye(n)[None, :, None, :])):
            s = (r4 * mask).reshape(m * n, m * n); assert abs(np.trace(s) - 1) < 1e-12
            least = min(least, np.linalg.eigvalsh(d * s - r)[0])
            for _ in range(20):
                A, B = povm(m, 4), povm(n, 4); win = rng.random((4, 4)) < .4
                p, q = (np.einsum('ijkl,aki,blj->ab', x.reshape(m, n, m, n), A, B).real[win].sum() for x in (r, s))
                room = min(room, d * q - p)
print(f'9. smallest eigenvalue of m sigma - rho: {least:.1e}; smallest m Pr(sigma wins) - Pr(rho wins) in 480 random tests: {room:.1e}')
assert least > -1e-12 and room > -1e-12

# 10. states of rank at most a local rank (Proposition 9.12): after normalizing the first marginal, separable states satisfy
# L_j L_k^* L_l = L_l L_k^* L_j, and generic ones violate the reduction criterion after some filter of the second party
def blocks(K):
    val, vec = np.linalg.eigh(np.einsum('iab,icb->ac', K, K.conj())); return np.einsum('ab,jbc->jac', vec / val ** .5 @ vec.conj().T, K)
sep, gen = 0, 9
for n, m in ((2, 3), (3, 3), (3, 4), (2, 5)):
    prod = np.einsum('am,jm,mb->jab', c(m, m), c(n, m), np.linalg.qr(c(m, m))[0])      # m product vectors
    L = blocks(prod); T = np.einsum('jab,kcb,lcd->jklad', L, L.conj(), L); sep = max(sep, abs(T - T.transpose(2, 1, 0, 3, 4)).max())
    K = c(n, m, m); top = max(np.linalg.eigvalsh(np.einsum('iba,ibc->ac', L.conj(), L))[-1] for L in (blocks(np.einsum('ij,jab->iab', c(n, n), K)) for _ in range(20)))
    gen = min(gen, top - 1)
print(f'10. exchange identity on separable states of low rank within {sep:.1e}; generic states exceed the reduction bound by at least {gen:.2f}')
assert sep < 1e-9 and gen > .01

# 11. two qubits (Proposition 9.12): in the filter normal form, the singular values of the correlation matrix add up to at most tr = 2c
# exactly when the state is PPT, which for two qubits means separable
spins = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]]); count = [0, 0]
for i in range(400):
    g = c(4, 4); r = g @ g.conj().T; r /= np.trace(r).real
    if i % 2: r = .45 * r + .55 * np.eye(4) / 4
    ppt = np.linalg.eigvalsh(r.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4))[0]
    for _ in range(200):
        for d in (0, 1):
            M = np.einsum('ikjk->ij' if d == 0 else 'kikj->ij', r.reshape(2, 2, 2, 2)); val, vec = np.linalg.eigh(2 * M)
            F = vec / val ** .5 @ vec.conj().T; F = np.kron(F, np.eye(2)) if d == 0 else np.kron(np.eye(2), F); r = F @ r @ F; r /= np.trace(r).real
    t = np.einsum('xy,iyx->i', r, np.array([np.kron(a, b) for a in spins for b in spins])).real.reshape(3, 3)
    total = np.linalg.svd(t)[1].sum(); assert abs(ppt) < 1e-6 or (total <= 1) == (ppt > 0), (total, ppt); count[int(ppt > 0)] += 1
print(f'11. two qubits: {count[1]} PPT and {count[0]} other random states, separated correctly by the sum of the singular values')
assert min(count) > 20
print('All checks passed.')
