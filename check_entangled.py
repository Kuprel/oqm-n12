"""Check the entangled composition of Section 9.3 without Lean: all steps are exact except parts 2 and 5."""
import itertools
from fractions import Fraction
import numpy as np

p = 7001
w = [132, 318, 2960, 2637, 1, 1]
points = [(87, 5352), (700, 562), (769, 1324), (1667, 5586), (2567, 2095), (2835, 5155), (3581, 4671), (4033, 1631), (5965, 6480), (6320, 3079), (6467, 6065)]
infinity = [(0, 1, 0), (1, 0, 0), (1, -1, 0), (1, 1, 0)]
six = [(0, 0, 1), (-1, 0, 1), (0, -1, 1), (0, 1, 1), (1, 0, 1), (-2, 0, 1)]

def M(x):
    x, y, z = x
    return [[x + z, 0, 0, 0, z], [0, y + z, 0, 0, z], [0, 0, x + y + 3 * z, 0, z], [0, 0, 0, x - y + 2 * z, z],
            [132 * z, 0, 2960 * z, 2637 * z, x], [0, 318 * z, 2960 * z, -2637 * z, y]]
pen = [M(e) for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
quad = list(itertools.combinations_with_replacement(range(3), 2))
cube = list(itertools.combinations_with_replacement(range(3), 3))
value = lambda monomials, x: [int(np.prod([x[i] for i in m], dtype=object)) for m in monomials]

def det(m):
    m = [[Fraction(v) for v in r] for r in m]; d = Fraction(1)
    for c in range(len(m)):
        k = next((i for i in range(c, len(m)) if m[i][c]), None)
        if k is None: return 0
        if k != c: m[c], m[k] = m[k], m[c]; d = -d
        d *= m[c][c]
        for i in range(c + 1, len(m)):
            f = m[i][c] / m[c][c]; m[i] = [u - f * v for u, v in zip(m[i], m[c])]
    return int(d)
minors = lambda x: [det([r for k, r in enumerate(M(x)) if k != s]) for s in range(6)]

# 1. the pencil: M(x)^T W M(y) is symmetric in x and y
gram = lambda i, j: [[sum(w[r] * pen[i][r][s] * pen[j][r][t] for r in range(6)) for t in range(5)] for s in range(5)]
assert all(gram(i, j) == gram(j, i) for i in range(3) for j in range(3))
print('1. M(x)^T W M(y) = M(y)^T W M(x)')

# 2. the two operators, their composition and the partial transposes, from the definitions
T = np.array(pen, dtype=float)                                  # variable, row, column
scale = np.sqrt(np.array(w, dtype=float)); T = T * scale[None, :, None]
K2 = np.zeros((6, 36, 25)); K3 = np.zeros((10, 216, 125))
for i in itertools.product(range(3), repeat=2):
    K2[quad.index(tuple(sorted(i)))] += np.einsum('ra,sb->rsab', T[i[0]], T[i[1]]).reshape(36, 25)
for i in itertools.product(range(3), repeat=3):
    K3[cube.index(tuple(sorted(i)))] += np.einsum('ra,sb,tc->rstabc', T[i[0]], T[i[1]], T[i[2]]).reshape(216, 125)
eps = np.zeros((25, 125))
for q in itertools.permutations(range(5)):
    sign = (-1) ** sum(q[a] > q[b] for a in range(5) for b in range(a + 1, 5))
    eps[q[0] * 5 + q[1], q[2] * 25 + q[3] * 5 + q[4]] = sign
R3 = K3 @ eps.T
X = np.einsum('are,brf->aebf', K2, K2); Y = np.einsum('are,brf->aebf', R3, R3)
Z = np.einsum('aebf,cedf->acbd', X, Y, optimize=True)
for name, V in (('X', X), ('Y', Y), ('Z', Z)):
    n = V.shape[0] * V.shape[1]; top = np.abs(V).max()
    low = np.linalg.eigvalsh(V.reshape(n, n) / top).min()
    err = np.abs(V - V.transpose(2, 1, 0, 3)).max() / top
    print(f'2. {name} on {V.shape[0]} x {V.shape[1]}: smallest eigenvalue {low:.1e}, distance to its partial transpose {err:.1e} (largest entry 1)')
    assert low > -1e-9 and err < 1e-9

# 3. the maximal minors
assert all(v == 0 for x in infinity for v in minors(x))
assert all(v % p == 0 for x in points for v in minors((*x, 1)))
assert det([minors(x) for x in six]) % p
print('3. the six maximal minors vanish at 4 points at infinity, vanish mod 7001 at 11 points, and are independent mod 7001')

# 4. the finite check: at each of the 11 points the conic or the cubic vanishes
def cut(R):
    for k, r in enumerate(R):
        if r[0] % p:
            return [q[1:] for q in R[:k]] + [[(r[0] * b - q[0] * a) % p for a, b in zip(r[1:], q[1:])] for q in R[k + 1:]]
    return [q[1:] for q in R]
leaves = 0
def check(n, a, b):
    global leaves
    if not a or not b: leaves += 1; return True
    if n == 0: return False
    return check(n - 1, cut(a), [q[1:] for q in b]) and check(n - 1, [q[1:] for q in a], cut(b))
rows = lambda monomials, P: [list(r) for r in zip(*[[v % p for v in value(monomials, x)] for x in P])]
for S in ([], [0], [2], [3], [0, 2], [0, 3], [2, 3]):
    rest = [j for j in range(4) if j not in S]
    a = rows(quad, [infinity[j] for j in S] + [(*x, 1) for x in points])
    b = rows(cube, [infinity[j] for j in rest] + [(*x, 1) for x in points])
    for _ in S: a = cut(a)
    for _ in rest: b = cut(b)
    assert check(11, a, b)
    if not S:
        n = leaves; control = check(10, [r[1:] for r in a], [r[1:] for r in b]); leaves = n
print(f'4. in each of {leaves} cases the conic or the cubic is zero; control: with ten points the check fails: {not control}')
assert not control

# 5. the diagonal entries of Z at (x0^2, cubic) do not all vanish
d = det([M((1, 0, 0))[k] for k in (0, 2)] + [M((-1, -1, -1))[k] for k in (0, 1, 3)])
diag = np.einsum('acac->ac', Z)[0]
print(f'5. witness determinant {d}; diagonal entries of Z at x0^2: smallest {diag.min():.1e}, largest {diag.max():.1e}')
assert d and diag.max() > 1
print('All checks passed.')
