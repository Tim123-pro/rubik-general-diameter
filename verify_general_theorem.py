#!/usr/bin/env python3
"""
Standard-library numerical and exact-simulator audit for:
  "A General Asymptotic Diameter Theorem for Parallelizable Twisty Puzzles"

Sections:
  [1] Exact asymptotic leading constants for all 6 puzzle families
  [2] Non-symmetric Z/mZ-graded interleaved singular-value mixing bound (Lemma 1)
  [3] Exact n1 x n2 x 1 Rubik's board simulator & tube-stage audit
  [4] Exact n1 x n2 x n3 180-deg cuboid simulator, parity, & tube-stage audit
  [5] Exact n x n x m square-tower cuboid dual-template & parity audit
  [6] Exact 3D m-slice Megaminx (dodecahedron) simulator & tube-stage audit
  [7] Exact n-Pyraminx simulator, spectator coverage, & end-to-end Double-Sweep test
  [8] Sharpness counterexample: n x 2 x 1 strip diameter vs counting bound
"""

import math
import random
from collections import deque
from itertools import permutations

# ==============================================================================
# Common permutation helpers (left-to-right composition: (pq)(x) = q(p(x)))
# ==============================================================================
def comp(p, q):
    return tuple(q[p[i]] for i in range(len(p)))

def inv(p):
    r = [0] * len(p)
    for i, v in enumerate(p):
        r[v] = i
    return tuple(r)

def comm(u, v):
    return comp(comp(u, v), comp(inv(u), inv(v)))

def conj(r, u):
    return comp(comp(r, u), inv(r))

def restrict(p, lst):
    mp = {v: k for k, v in enumerate(lst)}
    return tuple(mp[p[v]] for v in lst)

def cycle_type(p):
    seen = [False] * len(p)
    cs = []
    for i in range(len(p)):
        if not seen[i]:
            j = i; c = 0
            while not seen[j]:
                seen[j] = True; j = p[j]; c += 1
            if c > 1:
                cs.append(c)
    return tuple(sorted(cs))

def sgn(p):
    inv_c = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
    return 1 if inv_c % 2 == 0 else -1

def get_orbit(start, gens):
    orb = {start}; fr = [start]
    while fr:
        u = fr.pop()
        for g in gens:
            v = g[u]
            if v not in orb:
                orb.add(v); fr.append(v)
    return sorted(orb)

# ==============================================================================
# [1] Exact asymptotic leading constants for all 6 puzzle families
# ==============================================================================
print("[1] Exact asymptotic leading constants")

def ln_fact(n):
    return math.lgamma(n + 1)

# 1. Hypercubes n^d
for d in (3, 4, 5):
    Md = (2 ** (d - 1)) * math.factorial(d)
    kd = (2 ** (d - 2)) * math.factorial(d - 1)
    lnQ = ln_fact(Md) - 2 * d * ln_fact(kd)
    c_std = lnQ / kd
    c_sup = (ln_fact(Md) - math.log(2)) / kd
    print(f"    Hypercube d={d}: M={Md}, k={kd}, c*={c_std:.6f}, c_super={c_sup:.6f}")

# 2. Rubik's square / board n1 x n2 x 1
print(f"    Rubik's board n1 x n2 x 1: c_std = ln(6)/4 = {math.log(6)/4:.6f}, "
      f"c_super = ln(12)/4 = {math.log(12)/4:.6f}")

# 3. 180-deg cuboid n1 x n2 x n3
print(f"    180-deg cuboid n1 x n2 x n3 (per n_i n_j): c_std = ln(12)/4 = {math.log(12)/4:.6f}, "
      f"c_super = ln(48)/4 = {math.log(48)/4:.6f}")
print(f"      (cubic n x n x n 180-deg: 3*ln(12)/4 = {3*math.log(12)/4:.6f}, "
      f"3*ln(48)/4 = {3*math.log(48)/4:.6f})")

# 4. Square-tower cuboid n x n x m
c_sq_cap_std = math.log(70) / 4
c_sq_side_std = math.log(2520) / 2
c_sq_cap_sup = math.log(math.factorial(8) // 2) / 4
c_sq_side_sup = math.log(math.factorial(8) // 2) / 2
print(f"    Square cuboid n x n x m: cap_std={c_sq_cap_std:.6f} n^2, side_std={c_sq_side_std:.6f} nm; "
      f"cap_sup={c_sq_cap_sup:.6f} n^2, side_sup={c_sq_side_sup:.6f} nm")
print(f"      (at m=n: total_std={c_sq_cap_std+c_sq_side_std:.6f}, total_sup={c_sq_cap_sup+c_sq_side_sup:.6f})")

# 5. m-slice Megaminx (n = 2m+1 layers)
lnQ_mega = ln_fact(60) - 12 * ln_fact(5)
lnS_mega = ln_fact(60) - math.log(2)
print(f"    m-slice Megaminx: per m^2/ln m -> std={lnQ_mega:.6f}, super={lnS_mega:.6f} "
      f"(per n^2/ln n -> std={lnQ_mega/4:.6f}, super={lnS_mega/4:.6f})")

# 6. n-layer Pyraminx
lnQ_pyr = ln_fact(12) - 4 * ln_fact(3)
lnS_pyr = ln_fact(12) - math.log(2)
print(f"    n-layer Pyraminx: std={lnQ_pyr/3:.6f}, super={lnS_pyr/3:.6f}")

# ==============================================================================
# [2] Non-symmetric Z/mZ-graded interleaved singular-value mixing bound (Lemma 1)
# ==============================================================================
print("\n[2] Non-symmetric Z/mZ-graded interleaved singular-value mixing bound")
rng = random.Random(20261221)

def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

def mat_T(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]

def mat_sub(A, B):
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]

def spectral_norm(E, iters=60):
    # ||E||_{2->2} = sqrt(lambda_max(E^T E)) via power iteration on symmetric PSD E^T E
    n = len(E)
    M = mat_mul(mat_T(E), E)
    best = 0.0
    for trial in range(4):
        v = [rng.gauss(0, 1) for _ in range(n)]
        nm = math.sqrt(sum(x * x for x in v))
        v = [x / nm for x in v]
        for _ in range(iters):
            w = [sum(M[i][j] * v[j] for j in range(n)) for i in range(n)]
            nm = math.sqrt(sum(x * x for x in w))
            if nm < 1e-15:
                break
            v = [x / nm for x in w]
        w = [sum(M[i][j] * v[j] for j in range(n)) for i in range(n)]
        ray = sum(v[i] * w[i] for i in range(n))
        best = max(best, ray)
    return math.sqrt(max(0.0, best))

def make_Pi(N, m, shift):
    S = N * m
    Pi = [[0.0] * S for _ in range(S)]
    for b in range(m):
        b2 = (b + shift) % m
        for i in range(N):
            for j in range(N):
                Pi[b2 * N + i][b * N + j] = 1.0 / N
    return Pi

def perm_mat(perm):
    n = len(perm)
    U = [[0.0] * n for _ in range(n)]
    for x, y in enumerate(perm):
        U[y][x] = 1.0
    return U

max_op_err = 0.0
checked_trials = 0
for m in (1, 2, 3, 5):
    N = 5
    S = N * m
    Pi0 = make_Pi(N, m, 0)
    Pi1 = make_Pi(N, m, 1)
    for trial in range(50):
        # Build a non-symmetric doubly-stochastic graded transition matrix P = avg of random coset-shifting bijections
        k_gens = 6
        P = [[0.0] * S for _ in range(S)]
        for _ in range(k_gens):
            perm = [0] * S
            for b in range(m):
                b2 = (b + 1) % m
                imgs = list(range(b2 * N, (b2 + 1) * N))
                rng.shuffle(imgs)
                for i in range(N):
                    perm[b * N + i] = imgs[i]
            for x, y in enumerate(perm):
                P[y][x] += 1.0 / k_gens
        # Verify the exact hypothesis of Lemma 1: P^T P is irreducible on every coset!
        PTP = mat_mul(mat_T(P), P)
        irred = True
        for b in range(m):
            vis = {b * N}; fr = [b * N]
            while fr:
                u = fr.pop()
                for v in range(b * N, (b + 1) * N):
                    if PTP[v][u] > 1e-12 and v not in vis:
                        vis.add(v); fr.append(v)
            if len(vis) < N:
                irred = False
                break
        if not irred:
            continue
        E = mat_sub(P, Pi1)
        lam = spectral_norm(E)
        assert lam < 1.0 - 1e-6, f"Expected lam < 1, got {lam}"
        # Test interleaved product of length L=4 (both forward P and backward P^T!)
        L = 4
        shifts = [rng.randrange(m) for _ in range(L - 1)]
        Us = []
        for sh in shifts:
            perm = [0] * S
            for b in range(m):
                b2 = (b + sh) % m
                imgs = list(range(b2 * N, (b2 + 1) * N))
                rng.shuffle(imgs)
                for i in range(N):
                    perm[b * N + i] = imgs[i]
            Us.append(perm_mat(perm))
        # Forward: P U_{L-2} P ... U_0 P
        lhs = P
        rhs_err = E
        for U in Us:
            lhs = mat_mul(P, mat_mul(U, lhs))
            rhs_err = mat_mul(E, mat_mul(U, rhs_err))
        tot_shift = (L + sum(shifts)) % m
        Pi_tot = make_Pi(N, m, tot_shift)
        for i in range(S):
            for j in range(S):
                diff = abs(lhs[i][j] - (Pi_tot[i][j] + rhs_err[i][j]))
                max_op_err = max(max_op_err, diff)
                assert abs(rhs_err[i][j]) <= lam ** L + 1e-6
        # Backward: P^T U_{L-2} P^T ... U_0 P^T
        PT = mat_T(P)
        ET = mat_T(E)
        lhs_b = PT
        rhs_b = ET
        for U in Us:
            lhs_b = mat_mul(PT, mat_mul(U, lhs_b))
            rhs_b = mat_mul(ET, mat_mul(U, rhs_b))
        tot_shift_b = (-L + sum(shifts)) % m
        Pi_tot_b = make_Pi(N, m, tot_shift_b)
        for i in range(S):
            for j in range(S):
                diff = abs(lhs_b[i][j] - (Pi_tot_b[i][j] + rhs_b[i][j]))
                max_op_err = max(max_op_err, diff)
                assert abs(rhs_b[i][j]) <= lam ** L + 1e-6
        checked_trials += 1

print(f"    Verified {checked_trials} random non-symmetric graded chains (m in {{1,2,3,5}}), "
      f"max operator-identity error = {max_op_err:.2e}")

# ==============================================================================
# [3] Exact n1 x n2 x 1 Rubik's Board simulator (6x8x1 and 5x7x1)
# ==============================================================================
print("\n[3] Exact n1 x n2 x 1 Rubik's Board audit")

def audit_board(n1, n2):
    C1 = list(range(-(n1 - 1), n1, 2))
    C2 = list(range(-(n2 - 1), n2, 2))
    # Track tiles with position (x, y) AND V4 frame (sx, sy) in {(1,1),(1,-1),(-1,1),(-1,-1)}
    # Actually each tile starts at (x, y) with frame (1, 1); we track the action on tile slots (x, y, sx, sy)
    slots = [(x, y, sx, sy) for x in C1 for y in C2 for sx in (1, -1) for sy in (1, -1)]
    idx = {s: i for i, s in enumerate(slots)}
    def row_flip(v):
        p = list(range(len(slots)))
        for i, (x, y, sx, sy) in enumerate(slots):
            if x == v:
                p[i] = idx[(x, -y, sx, -sy)]
        return tuple(p)
    def col_flip(w):
        p = list(range(len(slots)))
        for i, (x, y, sx, sy) in enumerate(slots):
            if y == w:
                p[i] = idx[(-x, y, -sx, sy)]
        return tuple(p)
    I1 = [x for x in C1 if x > 0]
    I2 = [y for y in C2 if y > 0]
    # Check 4-move commutator [R_{+x}, C_{+y}] isolates the single orbit O(x, y)
    x0, y0 = I1[0], I2[0]
    c = comm(row_flip(x0), col_flip(y0))
    moved = [slots[i] for i in range(len(slots)) if c[i] != i]
    assert all(abs(s[0]) == x0 and abs(s[1]) == y0 for s in moved)
    assert len(moved) == 12  # 3 positions * 4 frames = 12 (i.e. 1 pure 3-cycle on the 4-tile orbit!)
    # Check tube-stage action & compensation on I = I1, Y = [y0]
    B_choices = [
        tuple(range(len(slots))),
        col_flip(y0),
        col_flip(-y0),
        comp(col_flip(y0), col_flip(-y0)),
    ]
    # Partition I1 into 2 buckets
    X0, X1 = I1[::2], I1[1::2]
    def prod(lst):
        p = tuple(range(len(slots)))
        for q in lst:
            p = comp(p, q)
        return p
    W_stage = comp(
        conj(B_choices[1], prod([row_flip(x) for x in X0])),
        conj(B_choices[2], prod([row_flip(x) for x in X1])),
    )
    A_bare = prod([row_flip(x) for x in I1])
    # Outside Y = {y0}, W_stage MUST agree identically with A_bare on EVERY slot (including middle row/col)!
    for i, (x, y, sx, sy) in enumerate(slots):
        if abs(y) != y0 or x == 0:
            assert W_stage[i] == A_bare[i], f"Board outside mismatch at {(x,y,sx,sy)}"
    # And W_stage^2 on outside = id (order 2 compensation)
    W2 = comp(W_stage, A_bare)
    for i, (x, y, sx, sy) in enumerate(slots):
        if abs(y) != y0 or x == 0:
            assert W2[i] == i
    print(f"    {n1}x{n2}x1 board ({len(slots)} oriented slots): 3-cycle isolation & tube-stage + compensation PASSED")

audit_board(6, 8)
audit_board(5, 7)

# ==============================================================================
# [4] Exact 180-deg Cuboid simulator (8 x 10 x 12)
# ==============================================================================
print("\n[4] Exact 8x10x12 180-degree Cuboid audit")

def make_cuboid180(n1, n2, n3):
    C1 = list(range(-(n1 - 1), n1, 2))
    C2 = list(range(-(n2 - 1), n2, 2))
    C3 = list(range(-(n3 - 1), n3, 2))
    B1, B2, B3 = n1 - 1, n2 - 1, n3 - 1
    stickers = []
    for x in C1:
        for y in C2:
            stickers.append((2, +1, x, y, +B3))
            stickers.append((2, -1, x, y, -B3))
    for x in C1:
        for z in C3:
            stickers.append((1, +1, x, +B2, z))
            stickers.append((1, -1, x, -B2, z))
    for y in C2:
        for z in C3:
            stickers.append((0, +1, +B1, y, z))
            stickers.append((0, -1, -B1, y, z))
    idx = {s: i for i, s in enumerate(stickers)}
    def turn180(axis, v):
        p = list(range(len(stickers)))
        for i, (a, sg, x, y, z) in enumerate(stickers):
            coords = [x, y, z]
            if coords[axis] == v:
                nc = [coords[j] if j == axis else -coords[j] for j in range(3)]
                nsg = sg if a == axis else -sg
                p[i] = idx[(a, nsg, nc[0], nc[1], nc[2])]
        return tuple(p)
    return stickers, idx, turn180, (B1, B2, B3), (C1, C2, C3)

st_c, idx_c, t180_c, (B1, B2, B3), (C1, C2, C3) = make_cuboid180(8, 10, 12)
assert len(st_c) == 2 * (8 * 10 + 8 * 12 + 10 * 12) == 592
# Automated (CR2) vanishing check on all generators and all 592 stickers of 8x10x12 cuboid
for ax_i, Cs in enumerate((C1, C2, C3)):
    for v_c in Cs:
        gv = t180_c(ax_i, v_c)
        for i, (a, sg, x, y, z) in enumerate(st_c):
            if abs(v_c) not in (abs(x), abs(y), abs(z)):
                assert gv[i] == i
I1_c = [x for x in C1 if 0 < x < B1]
I2_c = [y for y in C2 if 0 < y < B2]
# Check tube-stage on face +-z with I = I1_c, Y = [1, 3]
Yp1, Ym1 = t180_c(1, 1), t180_c(1, -1)
Yp3, Ym3 = t180_c(1, 3), t180_c(1, -3)
Zp, Zm = t180_c(2, B3), t180_c(2, -B3)
B_y1 = comm(Yp1, Zp)
B_y3 = comm(Ym3, Zm)
B_v0 = comp(B_y1, B_y3)
B_v1 = comp(comm(Yp1, Zm), comm(Yp3, Zp))
A_X0 = t180_c(0, 1)
A_X1 = comp(t180_c(0, 3), t180_c(0, 5))
A_all = comp(A_X0, A_X1)
W_cub = comp(conj(B_v0, A_X0), conj(B_v1, A_X1))
# Verify exact agreement with A_all on EVERY sticker outside face +-z with |x| in I1_c, |y| in {1, 3}
outside_checked = 0
for i, (a, sg, x, y, z) in enumerate(st_c):
    in_target = (a == 2 and abs(z) == B3 and abs(x) in I1_c and abs(y) in (1, 3))
    if not in_target:
        assert W_cub[i] == A_all[i], f"Cuboid outside mismatch at {(a,sg,x,y,z)}"
        outside_checked += 1
# Verify target action on every (x, y) in I1_c x {1, 3}
for x in I1_c:
    B_exp = B_v0 if x == 1 else B_v1
    for y in (1, 3):
        B_single = (B_y1 if y == 1 else B_y3) if x == 1 else (comm(Yp1, Zm) if y == 1 else comm(Yp3, Zp))
        exp = conj(B_single, t180_c(0, x))
        for i, (a, sg, sx, sy, sz) in enumerate(st_c):
            if a == 2 and abs(sz) == B3 and abs(sx) == x and abs(sy) == y:
                assert W_cub[i] == exp[i]
# Bounded n3=2 slab check (8x10x2 cuboid: no interior z-slices, verifying |G_pair|=96 and 12 visible 2-color states)
st_c2, idx_c2, t180_c2, (b1_2, b2_2, b3_2), (c1_2, c2_2, c3_2) = make_cuboid180(8, 10, 2)
ozp2 = [(2, +1, +1, +1, +b3_2), (2, -1, +1, -1, -b3_2), (2, +1, -1, -1, +b3_2), (2, -1, -1, +1, -b3_2)]
ozm2 = [(2, +1, -1, +1, +b3_2), (2, -1, -1, -1, -b3_2), (2, +1, +1, -1, +b3_2), (2, -1, +1, +1, -b3_2)]
ip2, im2 = [idx_c2[s] for s in ozp2], [idx_c2[s] for s in ozm2]
gens_c2 = [t180_c2(0, u) for u in c1_2] + [t180_c2(1, u) for u in c2_2] + [t180_c2(2, u) for u in c3_2]
id4_c = (0, 1, 2, 3)
Gp2 = {(id4_c, id4_c)}; q_c2 = deque([(id4_c, id4_c)])
while q_c2:
    u_c = q_c2.popleft()
    for g_c in gens_c2:
        rg = (tuple(ip2.index(g_c[i]) for i in ip2), tuple(im2.index(g_c[i]) for i in im2))
        nxt = (comp(u_c[0], rg[0]), comp(u_c[1], rg[1]))
        if nxt not in Gp2:
            Gp2.add(nxt); q_c2.append(nxt)
col_c2 = {(frozenset((p[0], p[2])), frozenset((m[0], m[2]))) for (p, m) in Gp2}
assert len(Gp2) == 96 and len(col_c2) == 12
print(f"    8x10x12 cuboid ({len(st_c)} stickers): (CR2) vanishing, tube-stage exact on all targets and {outside_checked} outside stickers; "
      f"8x10x2 bounded-n3 |G_pair|=96, visible=12 PASSED")

# ==============================================================================
# [5] Exact Square-Tower Cuboid simulator (10 x 10 x 12, dual templates)
# ==============================================================================
print("\n[5] Exact 10x10x12 Square-Tower Cuboid dual-template audit")

def make_sq_cuboid(n, m):
    C = list(range(-(n - 1), n, 2))
    Cz = list(range(-(m - 1), m, 2))
    B, Bz = n - 1, m - 1
    stickers = []
    for x in C:
        for y in C:
            stickers.append((2, +1, x, y, +Bz))
            stickers.append((2, -1, x, y, -Bz))
    for x in C:
        for z in Cz:
            stickers.append((1, +1, x, +B, z))
            stickers.append((1, -1, x, -B, z))
    for y in C:
        for z in Cz:
            stickers.append((0, +1, +B, y, z))
            stickers.append((0, -1, -B, y, z))
    idx = {s: i for i, s in enumerate(stickers)}
    def turn180(axis, v):
        p = list(range(len(stickers)))
        for i, (a, sg, x, y, z) in enumerate(stickers):
            coords = [x, y, z]
            if coords[axis] == v:
                nc = [coords[j] if j == axis else -coords[j] for j in range(3)]
                nsg = sg if a == axis else -sg
                p[i] = idx[(a, nsg, nc[0], nc[1], nc[2])]
        return tuple(p)
    def turnZ90(v, d=+1):
        p = list(range(len(stickers)))
        for i, (a, sg, x, y, z) in enumerate(stickers):
            if z == v:
                nx, ny = -d * y, d * x
                if a == 2: na, nsg = 2, sg
                elif a == 0: na, nsg = 1, d * sg
                else: na, nsg = 0, -d * sg
                p[i] = idx[(na, nsg, nx, ny, z)]
        return tuple(p)
    return stickers, idx, turn180, turnZ90, (B, Bz), (C, Cz)

st_sq, idx_sq, t180_sq, tZ90_sq, (B_sq, Bz_sq), (C_sq, Cz_sq) = make_sq_cuboid(10, 12)
assert len(st_sq) == 2 * 10 * 10 + 4 * 10 * 12 == 680
# Automated (CR2) vanishing check on all generators and all 680 stickers of 10x10x12 square cuboid
for ax_i in (0, 1):
    for v_s in C_sq:
        gv = t180_sq(ax_i, v_s)
        for i, (a, sg, x, y, z) in enumerate(st_sq):
            if abs(v_s) not in (abs(x), abs(y), abs(z)):
                assert gv[i] == i
for v_z in Cz_sq:
    gv = tZ90_sq(v_z, +1)
    for i, (a, sg, x, y, z) in enumerate(st_sq):
        if abs(v_z) not in (abs(x), abs(y), abs(z)):
            assert gv[i] == i
# Template 1 (z-cap): test disjoint-support isolation of [Y_{+3}, Z_{+Bz}] vs X_{+1} on ALL stickers
B_cap = comm(t180_sq(1, 3), tZ90_sq(Bz_sq, +1))
A_cap = t180_sq(0, 1)
W_cap = conj(B_cap, A_cap)
for i, (a, sg, x, y, z) in enumerate(st_sq):
    in_fib = (a == 2 and abs(z) == Bz_sq and {abs(x), abs(y)} == {1, 3})
    if not in_fib:
        assert W_cap[i] == A_cap[i], f"Square cuboid cap isolation failed at {(a,sg,x,y,z)}"

# Template 2 (side faces): test disjoint-support isolation of [X_{+1}, Y_{+B}] vs Z90(+3) on ALL stickers
B_side = comm(t180_sq(0, 1), t180_sq(1, B_sq))
A_side = tZ90_sq(3, +1)
W_side = conj(B_side, A_side)
for i, (a, sg, x, y, z) in enumerate(st_sq):
    in_fib = (a in (0, 1) and abs(z) == 3 and ((abs(x) == B_sq and abs(y) == 1) or (abs(y) == B_sq and abs(x) == 1)))
    if not in_fib:
        assert W_side[i] == A_side[i], f"Square cuboid side isolation failed at {(a,sg,x,y,z)}"

# Reproducible side-template certificate on (O_s^+(1,3), O_s^-(1,3)):
# Verify |H|=144, |C_tilde_side|=72, order-(5,3) & (3,5) single-commutator witnesses w1, w2, and |p1(K)|=|p2(K)|=20160.
fib_side = [s for s in st_sq if s[0] in (0, 1) and abs(s[4]) == 3 and {abs(s[2]), abs(s[3])} == {B_sq, 1}]
all_sq_gens = ([t180_sq(0, v) for v in C_sq] + [t180_sq(1, v) for v in C_sq]
               + [tZ90_sq(v, +1) for v in Cz_sq] + [tZ90_sq(v, -1) for v in Cz_sq])
orb_s1 = {idx_sq[fib_side[0]]}
q_sq = deque([idx_sq[fib_side[0]]])
while q_sq:
    u_s = q_sq.popleft()
    for g_s in all_sq_gens:
        v_s = g_s[u_s]
        if v_s not in orb_s1:
            orb_s1.add(v_s); q_sq.append(v_s)
o1_sq = sorted(orb_s1)
o2_sq = [idx_sq[(st_sq[i][0], st_sq[i][1], st_sq[i][2], st_sq[i][3], -st_sq[i][4])] for i in o1_sq]
assert len(o1_sq) == 8 and len(set(o2_sq)) == 8 and set(o1_sq).isdisjoint(set(o2_sq))
def rest_sq(g):
    return (tuple(o1_sq.index(g[i]) for i in o1_sq), tuple(o2_sq.index(g[i]) for i in o2_sq))
ap_sq, am_sq = rest_sq(A_side)
comms_sq = [comm(t180_sq(0, sa), t180_sq(1, sB)) for sa in (1, -1) for sB in (B_sq, -B_sq)] + \
           [comm(t180_sq(1, sa), t180_sq(0, sB)) for sa in (1, -1) for sB in (B_sq, -B_sq)]
H_sq_gens = []
for c_sq in comms_sq:
    p1_c, p2_c = rest_sq(c_sq)
    assert p1_c == p2_c
    H_sq_gens.append(p1_c)
id8_sq = tuple(range(8))
H_sq = {id8_sq}
q_h = deque([id8_sq])
while q_h:
    u_h = q_h.popleft()
    for g_h in H_sq_gens:
        v_h = comp(u_h, g_h)
        if v_h not in H_sq:
            H_sq.add(v_h); q_h.append(v_h)
assert len(H_sq) == 144
C_sq_set = {(conj(h_s, ap_sq), conj(h_s, am_sq)) for h_s in H_sq}
assert len(C_sq_set) == 72
h1_w = rest_sq(comm(t180_sq(1, 1), t180_sq(0, B_sq)))[0]
h2_w = rest_sq(comm(t180_sq(0, 1), t180_sq(1, B_sq)))[0]
w1_p, w1_m = comp(ap_sq, inv(conj(h1_w, ap_sq))), comp(am_sq, inv(conj(h1_w, am_sq)))
w2_p, w2_m = comp(ap_sq, inv(conj(h2_w, ap_sq))), comp(am_sq, inv(conj(h2_w, am_sq)))
def pow8(p, k):
    r = id8_sq
    for _ in range(k): r = comp(r, p)
    return r
assert pow8(w1_p, 5) == id8_sq and pow8(w1_m, 5) != id8_sq and pow8(w1_m, 3) == id8_sq
assert pow8(w2_p, 3) == id8_sq and pow8(w2_p, 5) != id8_sq and pow8(w2_m, 5) == id8_sq
# Exact length-22 single-chirality cap 3-cycles C_cap^+(1, 3) and C_cap^-(1, 3) on 10x10x12:
inner_cap = comm(t180_sq(0, 1), comm(t180_sq(1, 3), tZ90_sq(Bz_sq, +1)))
C_cap_p = comm(t180_sq(0, -1), inner_cap)
C_cap_m = comm(t180_sq(0, 3), inner_cap)
mv_cap_p = [i for i, v in enumerate(C_cap_p) if i != v]
mv_cap_m = [i for i, v in enumerate(C_cap_m) if i != v]
assert len(mv_cap_p) == 3 and len(mv_cap_m) == 3 and set(mv_cap_p).isdisjoint(set(mv_cap_m))
assert cycle_type(C_cap_p) == (3,) and cycle_type(C_cap_m) == (3,)
print(f"    10x10x12 square cuboid ({len(st_sq)} stickers): z-cap & side isolation + "
      f"side cert (|H|=144, |C_side|=72, w1/w2) + cap 3-cycles (3/680 each) PASSED")

# ==============================================================================
# [6] Exact 3D m-slice Megaminx (Dodecahedron) simulator (m=8, 4332 stickers)
# ==============================================================================
print("\n[6] Exact 3D m-slice Megaminx (m=8) audit")

phi = (1 + math.sqrt(5)) / 2
raw_normals = [
    (0, 1, phi), (0, -1, phi), (0, 1, -phi), (0, -1, -phi),
    (1, phi, 0), (-1, phi, 0), (1, -phi, 0), (-1, -phi, 0),
    (phi, 0, 1), (phi, 0, -1), (-phi, 0, 1), (-phi, 0, -1),
]
def vnorm(v):
    L = math.sqrt(sum(x * x for x in v)); return tuple(x / L for x in v)
def vdot(u, v): return sum(a * b for a, b in zip(u, v))
def vcross(u, v):
    return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])
def vsub(u, v): return tuple(a - b for a, b in zip(u, v))
def vscale(c, u): return tuple(c * a for a in u)

normals = [vnorm(v) for v in raw_normals]
adj_d = {}
for f in range(12):
    nbrs = [g for g in range(12) if g != f and vdot(normals[f], normals[g]) > 0.4]
    e1 = vnorm(vsub(normals[nbrs[0]], vscale(vdot(normals[nbrs[0]], normals[f]), normals[f])))
    e2 = vcross(normals[f], e1)
    nbrs.sort(key=lambda g: math.atan2(vdot(normals[g], e2), vdot(normals[g], e1)))
    adj_d[f] = nbrs

def rot72(f, steps=1):
    ang = steps * 2 * math.pi / 5
    c, s = math.cos(ang), math.sin(ang); u = normals[f]
    def R(v):
        uxv = vcross(u, v); uv = vdot(u, v)
        return tuple(v[i]*c + uxv[i]*s + u[i]*uv*(1-c) for i in range(3))
    return tuple(max(range(12), key=lambda h: vdot(R(normals[g]), normals[h])) for g in range(12))

rot_face = {(f, d): rot72(f, d) for f in range(12) for d in (1, -1)}
flags = [(f, adj_d[f][k], adj_d[f][(k + 1) % 5]) for f in range(12) for k in range(5)]
fidx = {fl: i for i, fl in enumerate(flags)}

m_mega = 8
# All three disjoint sticker classes on the shallow-cut m-slice dodecahedron:
#   (1) 12 central caps:        ('cap', f)                        for f in 0..11
#   (2) 60m edge-middle strips: ('strip', f, g, d)                for f in 0..11, g in adj_d[f], d in 0..m-1
#   (3) 60m^2 corner grids:     ('corner', (f, g1, g2), a, b)     for fl in flags, a,b in 0..m-1
for m_chk, exp_pf in [(1, 11), (2, 31), (3, 61), (8, 361)]:
    assert 1 + 5 * m_chk + 5 * m_chk * m_chk == exp_pf
st_m = (
    [('cap', f) for f in range(12)]
    + [('strip', f, g, d) for f in range(12) for g in adj_d[f] for d in range(m_mega)]
    + [('corner', fl, a, b) for fl in flags for a in range(m_mega) for b in range(m_mega)]
)
assert len(st_m) == 12 + 60 * m_mega + 60 * m_mega * m_mega == 4332
idx_m = {s: i for i, s in enumerate(st_m)}

def turn72(h, depth, d=1):
    R = rot_face[(h, d)]
    p = list(range(len(st_m)))
    for i, s in enumerate(st_m):
        if s[0] == 'cap':
            # Central cap rotates in place under depth-0 face turn (position fixed)
            pass
        elif s[0] == 'strip':
            _, f, g, dep = s
            if (h == f and depth == 0) or (h == g and depth == dep):
                p[i] = idx_m[('strip', R[f], R[g], dep)]
        else:
            _, (f, g1, g2), a, b = s
            if (h == f and depth == 0) or (h == g1 and depth == a) or (h == g2 and depth == b):
                p[i] = idx_m[('corner', (R[f], R[g1], R[g2]), a, b)]
    return tuple(p)

# Automated (CR2) check on all 24*m generators and all 4332 Megaminx stickers (vanishing for q in I = {1..m-1})
for h_c in range(12):
    for dep_c in range(1, m_mega):
        g_c = turn72(h_c, dep_c, +1)
        for i, s in enumerate(st_m):
            coords = () if s[0] == 'cap' else ((s[3],) if s[0] == 'strip' else (s[2], s[3]))
            if dep_c not in coords:
                assert g_c[i] == i, f"Megaminx (CR2) vanishing failed at {(h_c, dep_c, s)}"

# Test full tube-stage with I_0 = [1, 2], Y = [4, 5] on the entire 4332-sticker dodecahedron!
f0, g1, g2 = flags[0]
g3 = adj_d[f0][(adj_d[f0].index(g2) + 1) % 5]
Rf0 = turn72(f0, 0, +1)
P_y4 = comm(turn72(g2, 4, +1), conj(Rf0, turn72(g3, 4, +1)))
P_y5 = comm(turn72(g2, 5, +1), conj(Rf0, turn72(g3, 5, +1)))
# Single-chirality isolation check: [turn72(g1, 1, +1), P_y4] moves EXACTLY 3 stickers out of 4332!
C_iso_m = comm(turn72(g1, 1, +1), P_y4)
mv_m = [st_m[i] for i in range(len(st_m)) if C_iso_m[i] != i]
assert len(mv_m) == 3 and all(s[0] == 'corner' and (s[2], s[3]) == (1, 4) for s in mv_m)
# Tube stage check: W_m = conj(P_y4 * P_y5, A(1)) * conj(P_y4^-1 * P_y5, A(2))
A_m1, A_m2 = turn72(g1, 1, +1), turn72(g1, 2, +1)
A_mbare = comp(A_m1, A_m2)
W_m = comp(conj(comp(P_y4, P_y5), A_m1), conj(comp(inv(P_y4), P_y5), A_m2))
outside_m = 0
for i, s in enumerate(st_m):
    in_tgt = (s[0] == 'corner' and {s[2], s[3]} in ({1, 4}, {1, 5}, {2, 4}, {2, 5}))
    if not in_tgt:
        assert W_m[i] == A_mbare[i], f"Megaminx outside mismatch at {s}"
        outside_m += 1
# Order-5 compensation check: W_m followed by A_mbare^4 fixes ALL outside stickers (including 480 strips & 12 caps)!
A_comp4 = comp(comp(A_mbare, A_mbare), comp(A_mbare, A_mbare))
W_m_comp = comp(W_m, A_comp4)
for i, s in enumerate(st_m):
    in_tgt = (s[0] == 'corner' and {s[2], s[3]} in ({1, 4}, {1, 5}, {2, 4}, {2, 5}))
    if not in_tgt:
        assert W_m_comp[i] == i
print(f"    m=8 Megaminx ({len(st_m)} stickers = 12 caps + 480 strips + 3840 corners): "
      f"single-chirality 3-cycle (3/{len(st_m)}), (CR2) vanishing, tube-stage & order-5 comp on {outside_m} outside stickers PASSED")

# ==============================================================================
# [7] Exact n-Pyraminx simulator (n=12) + End-to-End Double-Sweep Verification
# ==============================================================================
print("\n[7] Exact n=12 Pyraminx & End-to-End Double-Sweep (Theorem 2.6) audit")

def make_pyraminx(n):
    stickers = []
    for f in range(4):
        for typ, target in [(0, n - 1), (1, n - 2)]:
            other = [j for j in range(4) if j != f]
            for x in range(target + 1):
                for y in range(target - x + 1):
                    z = target - x - y
                    b = [0, 0, 0, 0]
                    b[other[0]], b[other[1]], b[other[2]] = x, y, z
                    stickers.append((f, typ, tuple(b)))
    idx = {s: i for i, s in enumerate(stickers)}
    cycles = {0: (1, 2, 3), 1: (0, 3, 2), 2: (0, 1, 3), 3: (0, 2, 1)}
    def turn120(axis, k, d=+1):
        c = cycles[axis]
        mp = {axis: axis, c[0]: c[1], c[1]: c[2], c[2]: c[0]} if d == 1 else {axis: axis, c[1]: c[0], c[2]: c[1], c[0]: c[2]}
        p = list(range(len(stickers)))
        for i, (f, typ, b) in enumerate(stickers):
            if b[axis] == k:
                nf = mp[f]
                nb = [0, 0, 0, 0]
                for j in range(4): nb[mp[j]] = b[j]
                p[i] = idx[(nf, typ, tuple(nb))]
        return tuple(p)
    return stickers, idx, turn120

st_p, idx_p, t120_p = make_pyraminx(12)
assert len(st_p) == 4 * 12 * 12 == 576
# Automated (CR2) check on all 8*12 generators and all 576 stickers (k = 4 coordinates (b0,b1,b2,b3))
for ax_p in range(4):
    for dep_p in range(1, 12):
        gp = t120_p(ax_p, dep_p, +1)
        for i, (f, typ, b) in enumerate(st_p):
            if dep_p not in b:
                assert gp[i] == i, f"Pyraminx (CR2) vanishing failed at {(ax_p, dep_p, f, typ, b)}"
# Verify A3: on (UP+(2,3,6), UP-(2,3,6)), T(1,2) != T(3,6) yet they are conjugate by an explicit diagonal Alt(12) element!
rho_p = {0: (0, 2, 3, 1), 1: (3, 1, 0, 2), 2: (1, 3, 2, 0), 3: (2, 0, 1, 3)}
alt4_p = {(0, 1, 2, 3)}
while True:
    nxt_a = set(alt4_p)
    for g in alt4_p:
        for r in rho_p.values():
            nxt_a.add(tuple(r[g[j]] for j in range(4)))
    if len(nxt_a) == len(alt4_p): break
    alt4_p = nxt_a
alt4_p = sorted(alt4_p)
def orb_list_pyr(b_base):
    res = []
    for sig in alt4_p:
        b_vec = tuple(b_base[sig.index(j)] for j in range(4))
        res.append(idx_p[(sig[0], 0, b_vec)])
    return res
op_236 = orb_list_pyr((0, 2, 3, 6))
om_236 = orb_list_pyr((0, 6, 3, 2))
a1_p, a1_m = restrict(t120_p(1, 2, +1), op_236), restrict(t120_p(1, 2, +1), om_236)
a3_p, a3_m = restrict(t120_p(3, 6, +1), op_236), restrict(t120_p(3, 6, +1), om_236)
assert (a1_p, a1_m) != (a3_p, a3_m)
def get_3cyc(perm):
    for i, v in enumerate(perm):
        if i != v:
            return (i, v, perm[v])
c1p, c1m = get_3cyc(a1_p), get_3cyc(a1_m)
c3p, c3m = get_3cyc(a3_p), get_3cyc(a3_m)
assert set(c1p).isdisjoint(set(c1m)) and set(c3p).isdisjoint(set(c3m))
rem1 = [i for i in range(12) if i not in c1p and i not in c1m]
rem3 = [i for i in range(12) if i not in c3p and i not in c3m]
inv_s0 = [0] * 12
for u, v in list(zip(c1p, c3p)) + list(zip(c1m, c3m)) + list(zip(rem1, rem3)):
    inv_s0[u] = v
if sgn(inv_s0) == -1:
    inv_s0[rem1[0]], inv_s0[rem1[1]] = inv_s0[rem1[1]], inv_s0[rem1[0]]
assert sgn(inv_s0) == 1
s0_alt12 = inv(tuple(inv_s0))
assert conj(s0_alt12, a1_p) == a3_p and conj(s0_alt12, a1_m) == a3_m

# Explicit conjugator-length check (B12): 12 words R_f^k P_f(y) R_f^{-k} reach all 440 3-cycles in <= 90 moves => L0 <= 900
import heapq
pyr_axes = {0: (1, 2, 3), 1: (0, 3, 2), 2: (0, 1, 3), 3: (0, 2, 1)}
pyr_orb12 = op_236
pyr_gens_12 = []
for f_p in range(4):
    _, a2_p, a3_p_ax = pyr_axes[f_p]
    Rf_p = t120_p(f_p, 0, +1)
    Rf_pi = t120_p(f_p, 0, -1)
    Pf_p = comm(t120_p(a2_p, 3, +1), conj(Rf_p, t120_p(a3_p_ax, 3, +1)))
    for Rk_p, L_p in [(tuple(range(len(st_p))), 8), (Rf_p, 10), (Rf_pi, 10)]:
        w_p = conj(Rk_p, Pf_p)
        r_p = tuple(pyr_orb12.index(w_p[s]) for s in pyr_orb12)
        pyr_gens_12.append((r_p, L_p))
        pyr_gens_12.append((inv(r_p), L_p))
dist_3c = {}
pq_3c = []
for g_p, Lg_p in pyr_gens_12:
    mv_p = [i for i in range(12) if g_p[i] != i]
    assert len(mv_p) == 3
    a_p = min(mv_p); b_p = g_p[a_p]; d_p = g_p[b_p]
    if (a_p, b_p, d_p) not in dist_3c or Lg_p < dist_3c[(a_p, b_p, d_p)]:
        dist_3c[(a_p, b_p, d_p)] = Lg_p
        heapq.heappush(pq_3c, (Lg_p, (a_p, b_p, d_p)))
while pq_3c:
    c_p, (a_p, b_p, d_p) = heapq.heappop(pq_3c)
    if c_p > dist_3c[(a_p, b_p, d_p)]:
        continue
    for g_p, Lg_p in pyr_gens_12:
        na, nb, nd = g_p[a_p], g_p[b_p], g_p[d_p]
        mn = min(na, nb, nd)
        if nb == mn: na, nb, nd = nb, nd, na
        elif nd == mn: na, nb, nd = nd, na, nb
        nc = c_p + 2 * Lg_p
        if (na, nb, nd) not in dist_3c or nc < dist_3c[(na, nb, nd)]:
            dist_3c[(na, nb, nd)] = nc
            heapq.heappush(pq_3c, (nc, (na, nb, nd)))
assert len(dist_3c) == 440 and max(dist_3c.values()) == 90

# Verify single-orbit 3-cycle isolation for UP+(1,3,7) and DN+(1,3,6)
P_p3 = comm(t120_p(2, 3, +1), conj(t120_p(0, 0, +1), t120_p(3, 3, +1)))
C1_p = comm(t120_p(1, 1, +1), P_p3)
C2_up = comm(t120_p(3, 7, +1), C1_p)
C2_dn = comm(t120_p(3, 6, +1), C1_p)
assert sum(1 for i, v in enumerate(C2_up) if i != v) == 3
assert sum(1 for i, v in enumerate(C2_dn) if i != v) == 3

# End-to-end algorithmic test of the Sequential Color-Matching Double Sweep (Theorem 2.6)!
# Test on a scrambled 10 x 5 triangular-grid twin-fiber box with non-abelian color action (S_4 on 6 color states)!
S4_list = list(permutations(range(4)))
def col_of(p):
    return tuple(0 if p[i] in (0, 2) else 1 for i in range(4))
def act_c(c, g):
    out = [0] * 4
    for i in range(4):
        out[g[i]] = c[i]
    return tuple(out)
u0_col = (0, 1, 0, 1)
all_cols = sorted(set(col_of(p) for p in S4_list))
assert len(all_cols) == 6
solver_tbl = {}
for c1 in all_cols:
    for c2 in all_cols:
        for g in S4_list:
            if act_c(c1, g) == c2:
                solver_tbl[(c1, c2)] = g
                break

lx, ly = 10, 5
N_tot = 40
UP_state = {(x, y): rng.choice(all_cols) for x in range(lx) for y in range(ly)}
DN_state = {(x, y): rng.choice(all_cols) for x in range(lx) for y in range(ly)}

U_perm = {}
target_V = {}
for y in range(ly):
    target_V[(N_tot - 0 - y, y)] = u0_col
for x in range(lx):
    for y in range(ly):
        z = N_tot - x - y
        g = solver_tbl[(UP_state[(x, y)], target_V[(z, y)])]
        U_perm[(x, y)] = g
        d_prime = act_c(DN_state[(x, y)], g)
        if x < lx - 1:
            target_V[(z - 1, y)] = d_prime

for x in range(lx):
    for y in range(ly):
        UP_state[(x, y)] = act_c(UP_state[(x, y)], U_perm[(x, y)])
        DN_state[(x, y)] = act_c(DN_state[(x, y)], U_perm[(x, y)])

for x in range(1, lx):
    for y in range(ly):
        z = N_tot - x - y
        assert UP_state[(x, y)] == DN_state[(x - 1, y)] == target_V[(z, y)]
for y in range(ly):
    assert UP_state[(0, y)] == u0_col

for y in range(ly):
    for x in range(1, lx):
        z = N_tot - x - y
        h = solver_tbl[(target_V[(z, y)], u0_col)]
        UP_state[(x, y)] = act_c(UP_state[(x, y)], h)
        DN_state[(x - 1, y)] = act_c(DN_state[(x - 1, y)], h)

assert all(UP_state[(x, y)] == u0_col for x in range(lx) for y in range(ly))
assert all(DN_state[(x, y)] == u0_col for x in range(lx - 1) for y in range(ly))

# Sanity check of Lemma 6.6 / Table 3 5-region disjoint tiling count at n = 10^6:
n_t = 10**6
lx_t = int(n_t // (math.log(n_t) ** 2))
ly_t = int(n_t // (math.log(n_t) ** 4))
ymin_t = 4 * lx_t
ymax_t = (n_t - 1 - 4 * lx_t) // 2
R_t = (ymax_t - ymin_t + 1) // ly_t
covered_pairs = 0
for r_i in range(R_t):
    yr = ymin_t + r_i * ly_t
    yhi = yr + ly_t - 1
    xhi = min(yr - 2 * lx_t, n_t - 1 - 2 * yhi - 2 * lx_t)
    if xhi >= 2 * lx_t:
        Qr = (xhi - 2 * lx_t + 1) // (lx_t + ly_t + 1)
        covered_pairs += Qr * (2 * (lx_t - 1) * ly_t)
def count_triples(S):
    tot = 0
    for x in range(1, S // 3):
        y_hi = (S - x - 1) // 2
        if y_hi > x:
            tot += (y_hi - x)
    return tot
tot_pairs = count_triples(n_t - 1) + count_triples(n_t - 2)
resid_pairs = tot_pairs - covered_pairs
resid_ratio = resid_pairs / (n_t**2 / (math.log(n_t) ** 2))
assert 0 < resid_ratio < 31.0 / 6.0, f"Unexpected Pyraminx residual ratio: {resid_ratio}"
print(f"    n=12 Pyraminx ({len(st_p)} stickers): (CR2) vanishing, T(3,z) Alt(12)-conjugate to T(1,x), "
      f"single-orbit 3-cycles (UP & DN), {lx}x{ly} Double-Sweep, n=10^6 residual ({resid_ratio:.4f} < 31/6) PASSED")

# ==============================================================================
# [8] Sharpness counterexample: n x 2 x 1 strip diameter & labelled parity bound
# ==============================================================================
print("\n[8] Sharpness counterexample (n x 2 x 1 strip & general n1 x n2 x 1 bound)")
for m_bfs in (1, 2):
    N_bfs = 8 * m_bfs
    def mk_strip_gen(kind, idx_r):
        p = list(range(N_bfs))
        def sf(orb, s1, s2):
            for side in (0, 1):
                a, b = 8*orb + 2*s1 + side, 8*orb + 2*s2 + (1 - side)
                p[a], p[b] = b, a
        if kind == 'R+': sf(idx_r, 0, 1)
        elif kind == 'R-': sf(idx_r, 2, 3)
        elif kind == 'C+':
            for orb in range(m_bfs): sf(orb, 0, 3)
        elif kind == 'C-':
            for orb in range(m_bfs): sf(orb, 1, 2)
        return tuple(p)
    sgens = [mk_strip_gen('C+', 0), mk_strip_gen('C-', 0)] + \
            [mk_strip_gen('R+', k) for k in range(m_bfs)] + \
            [mk_strip_gen('R-', k) for k in range(m_bfs)]
    id_st = tuple(range(N_bfs))
    dist_st = {id_st: 0}
    q_st = deque([id_st])
    while q_st:
        cur = q_st.popleft()
        d_cur = dist_st[cur]
        for g_st in sgens:
            nxt = comp(cur, g_st)
            if nxt not in dist_st:
                dist_st[nxt] = d_cur + 1; q_st.append(nxt)
    init_c = tuple(side for _ in range(m_bfs) for _ in range(4) for side in (0, 1))
    col_dist = {}
    for s, d_s in dist_st.items():
        c_s = tuple(init_c[inv(s)[i]] for i in range(N_bfs))
        if c_s not in col_dist or d_s < col_dist[c_s]:
            col_dist[c_s] = d_s
    assert len(dist_st) == 24 ** m_bfs and len(col_dist) == 6 ** m_bfs
    x_star = id_st
    for k in range(m_bfs):
        x_star = comp(x_star, mk_strip_gen('R+', k))
    c_star = tuple(init_c[inv(x_star)[i]] for i in range(N_bfs))
    for k in range(m_bfs):
        assert c_star[8*k + 0] != c_star[8*k + 6]
    assert dist_st[x_star] == m_bfs and col_dist[c_star] == m_bfs

# Verify A4: labelled-strip pre-reduction to Alt(4)^m requires exact worst-case ceil(m/2) moves (m = 1..8)
for m_par in range(1, 9):
    all_mask = (1 << m_par) - 1
    p_gens = [1 << k for k in range(m_par)] + [all_mask]
    p_dist = {0: 0}
    q_p = deque([0])
    while q_p:
        u_p = q_p.popleft()
        for pg in p_gens:
            v_p = u_p ^ pg
            if v_p not in p_dist:
                p_dist[v_p] = p_dist[u_p] + 1; q_p.append(v_p)
    assert len(p_dist) == (1 << m_par) and max(p_dist.values()) == (m_par + 1) // 2
print("    Exact BFS: 2x2x1 (|super|=24, |2col|=6, dist=1); 4x2x1 (|super|=576, |2col|=36, dist=2); "
      "labelled parity pre-reduction worst-case = ceil(m/2) for m=1..8 PASSED")

for n in (20, 100, 1000, 10000):
    m = n // 2
    lb_diam = m
    g = n + 2
    lnS_super = m * math.log(24)
    counting_bound = lnS_super / math.log(g)
    print(f"    n={n:5d}x2x1: exact chi_x diam >= {lb_diam:4d}, super counting bound = {counting_bound:7.2f} "
          f"(ratio >= {lb_diam/counting_bound:.2f})")
assert 500 > (500 * math.log(24)) / math.log(1002)

print("\nALL CHECKS PASSED")
