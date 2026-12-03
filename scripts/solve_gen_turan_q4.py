"""
Full-Q4 Two-Tier Opposite-Face Pigeonhole + (0,2) Envelope Flag-Algebra SDP Solver
for Generalized Hypercube Turan Densities (Cycle 15):
  1. delta(Q_n, C_6, C_4)  [ABOT 2023 Thm 6: <= 0.1625; Balogh-Lidicky: <= 0.06875]
  2. delta(Q_n, C_4, Q_3)  [ABOT 2023 Thm 1: <= 2/3 = 0.666667]
  3. delta(Q_n, C_6, Q_3)  [ABOT 2023 Thm 5: 1/24 <= delta <= 1 - alpha*log(3)/24]

Every single block ((0,1), (1,2), (0,2), and all Q2->Q3 blocks) uses ordered
coordinate tuples / full stabilizer averaging, guaranteeing strict Aut(Q3) and
Aut(Q4) invariance with exact common denominator L3 = 96, L4 = 768.
"""
import itertools, os, time
import numpy as np
import cvxpy as cp

CERT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "certs")
os.makedirs(CERT_DIR, exist_ok=True)

def cube_edges(d):
    edges = []
    for v in range(1 << d):
        for b in range(d):
            if not ((v >> b) & 1):
                edges.append((v, v | (1 << b)))
    return edges

def edge_autos(d):
    es = cube_edges(d)
    eidx = {e: i for i, e in enumerate(es)}
    eidx.update({(v, u): i for (u, v), i in list(eidx.items())})
    autos = []
    for mask in range(1 << d):
        for perm in itertools.permutations(range(d)):
            vmap = [sum((1 << i) for i in range(d) if (v >> perm[i]) & 1) ^ mask for v in range(1 << d)]
            autos.append(tuple(eidx[(vmap[u], vmap[v])] for u, v in es))
    return autos

edges2, edges3, edges4 = cube_edges(2), cube_edges(3), cube_edges(4)
e2_idx = {e: i for i, e in enumerate(edges2)}; e2_idx.update({(v,u): i for (u,v), i in list(e2_idx.items())})
e3_idx = {e: i for i, e in enumerate(edges3)}; e3_idx.update({(v,u): i for (u,v), i in list(e3_idx.items())})
e4_idx = {e: i for i, e in enumerate(edges4)}; e4_idx.update({(v,u): i for (u,v), i in list(e4_idx.items())})
autos3 = edge_autos(3)

# C4 and C6 masks in Q3
c4_masks3 = []
for cs in itertools.combinations(range(3), 2):
    rem = [c for c in range(3) if c not in cs][0]
    for fix in (0, 1):
        base = fix << rem
        vs = [base, base | (1 << cs[0]), base | (1 << cs[0]) | (1 << cs[1]), base | (1 << cs[1])]
        c4_masks3.append(sum(1 << e3_idx[(vs[i], vs[(i+1)%4])] for i in range(4)))

adj3 = [[] for _ in range(8)]
for u, v in edges3: adj3[u].append(v); adj3[v].append(u)
c6_masks3 = sorted({
    sum(1 << e3_idx[(p[i], p[(i+1)%6])] for i in range(6))
    for p in itertools.permutations(range(8), 6)
    if p[0] == min(p) and p[1] < p[5] and all(p[(i+1)%6] in adj3[p[i]] for i in range(6))
})
assert len(c4_masks3) == 6 and len(c6_masks3) == 16

# Q4 facets (8 Q3s)
q4_facets = []
for d in range(4):
    rem = [c for c in range(4) if c != d]
    for fix in (0, 1):
        base = fix << d
        vmap = [base | sum((1 << rem[j]) for j in range(3) if (b >> j) & 1) for b in range(8)]
        q4_facets.append(tuple(e4_idx[(vmap[u], vmap[v])] for u, v in edges3))

# 24 Q2-triples in Q4
q4_q2_triples = []
for cs in itertools.combinations(range(4), 2):
    rem = [c for c in range(4) if c not in cs]
    cA, cB = rem[0], rem[1]
    for fA in (0, 1):
        for fB in (0, 1):
            base = (fA << cA) | (fB << cB)
            vC = [base | sum((1 << cs[j]) for j in range(2) if (b >> j) & 1) for b in range(4)]
            eC = tuple(e4_idx[(vC[u], vC[v])] for u, v in edges2)
            vCA = [v ^ (1 << cA) for v in vC]
            eA = tuple([e4_idx[(vCA[u], vCA[v])] for u, v in edges2] + [e4_idx[(vC[v], vCA[v])] for v in range(4)])
            vCB = [v ^ (1 << cB) for v in vC]
            eB = tuple([e4_idx[(vCB[u], vCB[v])] for u, v in edges2] + [e4_idx[(vC[v], vCB[v])] for v in range(4)])
            q4_q2_triples.append((eC, eA, eB))
assert len(q4_q2_triples) == 24

# 384 (0, 2) ordered disjoint Q2-pairs at a vertex in Q4: (eA4, eB4)
# For each v0 in 0..15, ordered pair (a0, a1), ordered disjoint pair (b0, b1):
# 4 edges of oriented Q2(v0, a0, a1):
#   e0 = (v0, v0^a0), e1 = (v0, v0^a1), e2 = (v0^a0, v0^a0^a1), e3 = (v0^a1, v0^a0^a1)
def q2_oriented_edges(v0, c0, c1, eidx):
    v1 = v0 ^ (1 << c0); v2 = v0 ^ (1 << c1); v3 = v1 ^ (1 << c1)
    return (eidx[(v0, v1)], eidx[(v0, v2)], eidx[(v1, v3)], eidx[(v2, v3)])

q4_02_pairs = []
for v0 in range(16):
    for cA in itertools.permutations(range(4), 2):
        rem = [c for c in range(4) if c not in cA]
        for cB in itertools.permutations(rem, 2):
            q4_02_pairs.append((q2_oriented_edges(v0, cA[0], cA[1], e4_idx),
                                q2_oriented_edges(v0, cB[0], cB[1], e4_idx)))
assert len(q4_02_pairs) == 384

# 48 oriented Q2s inside Q3 (for per-facet W_02(F) envelope!)
q3_02_squares = []
for v0 in range(8):
    for cA in itertools.permutations(range(3), 2):
        q3_02_squares.append(q2_oriented_edges(v0, cA[0], cA[1], e3_idx))
assert len(q3_02_squares) == 48

def make_q3_from_q2_wing(m2, w8):
    m3 = 0
    for i, (u, v) in enumerate(edges2):
        if (m2 >> i) & 1: m3 |= 1 << e3_idx[(u, v)]
        if (w8 >> i) & 1: m3 |= 1 << e3_idx[(u + 4, v + 4)]
    for v in range(4):
        if (w8 >> (4 + v)) & 1: m3 |= 1 << e3_idx[(v, v + 4)]
    return m3

q2_full_autos = []
for mask2 in range(4):
    for perm2 in itertools.permutations(range(2)):
        vmap = tuple(sum((1 << i) for i in range(2) if (v >> perm2[i]) & 1) ^ mask2 for v in range(4))
        emap = tuple(e2_idx[(vmap[u], vmap[v])] for u, v in edges2)
        wmap = emap + tuple(4 + vmap[v] for v in range(4))
        q2_full_autos.append((emap, wmap))

q2_reps = []; q2_to_rep = [None] * 16
for c in range(16):
    if q2_to_rep[c] is not None: continue
    tid = len(q2_reps); q2_reps.append(c)
    for emap, wmap in q2_full_autos:
        nc = sum((1 << emap[i]) for i in range(4) if (c >> i) & 1)
        if q2_to_rep[nc] is None:
            inv_w = [0] * 8
            for i in range(8): inv_w[wmap[i]] = i
            q2_to_rep[nc] = (tid, tuple(inv_w))
q2_stabs_w = [[wmap for emap, wmap in q2_full_autos if sum((1 << emap[i]) for i in range(4) if (rep >> i) & 1) == rep] for rep in q2_reps]

v_e_autos3 = []
for mask in range(8):
    for perm in itertools.permutations(range(3)):
        vm = tuple(sum((1 << i) for i in range(3) if (v >> perm[i]) & 1) ^ mask for v in range(8))
        em = tuple(e3_idx[(vm[u], vm[v])] for u, v in edges3)
        v_e_autos3.append((em, vm))

f0_e = q4_facets[6]; f1_e = q4_facets[7]
bridge_e = tuple(e4_idx[(v, v + 8)] for v in range(8))
cross_f = q4_facets[:6]
bridge_c4s = [(i, u, v) for i, (u, v) in enumerate(edges3)]
f0_map = {e: i for i, e in enumerate(f0_e)}
f1_map = {e: i for i, e in enumerate(f1_e)}
br_map = {e: i for i, e in enumerate(bridge_e)}
cf_decomp = []
for cf in cross_f:
    l0 = [(j, f0_map[e]) for j, e in enumerate(cf) if e in f0_map]
    l1 = [(j, f1_map[e]) for j, e in enumerate(cf) if e in f1_map]
    lb = [(j, br_map[e]) for j, e in enumerate(cf) if e in br_map]
    cf_decomp.append((l0, l1, lb))

def solve_problem(tag, forbid, target_masks, Kf, Ke):
    ts = time.time()
    valid3 = []
    for c in range(4096):
        if forbid == "C4" and any((c & m) == m for m in c4_masks3): continue
        if forbid == "Q3" and c == 4095: continue
        valid3.append(c)
    canon3 = [-1]*4096; reps3 = []
    for c in valid3:
        if canon3[c] != -1: continue
        cid = len(reps3); reps3.append(c)
        for mp in autos3:
            nc = 0; x = c
            while x: lsb = x & -x; nc |= 1 << mp[lsb.bit_length()-1]; x ^= lsb
            canon3[nc] = cid
    nc = len(reps3)
    dens3 = np.array([sum(1 for m in target_masks if (c & m) == m) / float(len(target_masks)) for c in reps3])

    # Q3 blocks: (0,1) + (1,2) t in {0,1}
    q3_blocks = []
    M = np.zeros((nc, 2, 2)); cnt = 0
    for v0 in range(8):
        for cA, cB in itertools.permutations(range(3), 2):
            eA = e3_idx[(v0, v0^(1<<cA))]; eB = e3_idx[(v0, v0^(1<<cB))]; cnt += 1
            for hid, Hc in enumerate(reps3): M[hid, (Hc>>eA)&1, (Hc>>eB)&1] += 1.0
    assert cnt == 48
    q3_blocks.append((2, (0.5*(M+np.transpose(M,(0,2,1)))/cnt).reshape(nc, 4)))
    for t in (0, 1):
        M = np.zeros((nc, 8, 8)); cnt = 0
        for v0 in range(8):
            for cS in range(3):
                eS = e3_idx[(v0, v0^(1<<cS))]
                rem = [c for c in range(3) if c != cS]
                for cA, cB in itertools.permutations(rem, 2):
                    esA = (e3_idx[(v0, v0^(1<<cA))], e3_idx[(v0^(1<<cS), v0^(1<<cS)^(1<<cA))], e3_idx[(v0^(1<<cA), v0^(1<<cS)^(1<<cA))])
                    esB = (e3_idx[(v0, v0^(1<<cB))], e3_idx[(v0^(1<<cS), v0^(1<<cS)^(1<<cB))], e3_idx[(v0^(1<<cB), v0^(1<<cS)^(1<<cB))])
                    cnt += 1
                    for hid, Hc in enumerate(reps3):
                        if ((Hc >> eS) & 1) != t: continue
                        fa = ((Hc>>esA[0])&1) | (((Hc>>esA[1])&1)<<1) | (((Hc>>esA[2])&1)<<2)
                        fb = ((Hc>>esB[0])&1) | (((Hc>>esB[1])&1)<<1) | (((Hc>>esB[2])&1)<<2)
                        M[hid, fa, fb] += 1.0
        assert cnt == 48
        q3_blocks.append((8, (0.5*(M+np.transpose(M,(0,2,1)))/cnt).reshape(nc, 64)))

    # Per-facet (0,2) square frequency matrix W02_mat[cid, f] (nc x nf02)
    nf02 = 15 if forbid == "C4" else 16
    W02_mat = np.zeros((nc, nf02))
    for hid, Hc in enumerate(reps3):
        for es in q3_02_squares:
            f = ((Hc>>es[0])&1) | (((Hc>>es[1])&1)<<1) | (((Hc>>es[2])&1)<<2) | (((Hc>>es[3])&1)<<3)
            W02_mat[hid, f] += 1.0 / 48.0

    # Baseline Q3 solve
    lam3 = cp.Variable()
    Q3d = [cp.Variable((nf, nf), PSD=True) for nf, _ in q3_blocks]
    e3 = dens3.copy()
    for (nf, Mf), Q in zip(q3_blocks, Q3d): e3 = e3 + Mf @ cp.vec(Q, order="C")
    cp.Problem(cp.Minimize(lam3), [e3 <= lam3]).solve(solver=cp.CLARABEL, verbose=False)
    v3 = dens3.copy()
    for (nf, Mf), Q in zip(q3_blocks, Q3d): v3 += Mf @ Q.value.reshape(-1)
    order_s = np.argsort(lam3.value - v3)
    print(f"\n================ {tag} (Q3 <= {lam3.value:.8f}) ================", flush=True)

    S_flag = set(order_s[:Kf].tolist()); S_enum = set(order_s[:Ke].tolist())
    sf_sorted = sorted(S_flag); se_sorted = sorted(S_enum)
    q3_to_sf = {fid: pos for pos, fid in enumerate(sf_sorted)}

    q2_blocks = []
    for tid, rep in enumerate(q2_reps):
        if forbid == "C4" and rep == 15: continue
        wlist = [w for w in range(256) if canon3[make_q3_from_q2_wing(rep, w)] in S_flag]
        if len(wlist) <= 1: continue
        w2i = {w: idx for idx, w in enumerate(wlist)}
        fpos = [q3_to_sf[canon3[make_q3_from_q2_wing(rep, w)]] for w in wlist]
        st_idx = np.array([[w2i[sum((1 << wm[i]) for i in range(8) if (w >> i) & 1)] for w in wlist] for wm in q2_stabs_w[tid]], dtype=np.int32)
        q2_blocks.append((tid, len(wlist), wlist, w2i, fpos, st_idx))
    print(f"  Q2->Q3 blocks ({len(q2_blocks)}): dims={[b[1] for b in q2_blocks]}", flush=True)

    vl = [c for c in valid3 if canon3[c] in S_enum]
    q4_list = []; q4_faces = []
    for cid0 in se_sorted:
        c0 = reps3[cid0]
        st0 = [(em, vm) for em, vm in v_e_autos3 if sum((1 << em[i]) for i in range(12) if (c0 >> i) & 1) == c0]
        c0_parts = [sum((1 << j) for j, idx in l0 if (c0 >> idx) & 1) for l0, _, _ in cf_decomp]
        seen = set()
        for c1 in vl:
            if canon3[c1] < cid0: continue
            c1_parts = [sum((1 << j) for j, idx in l1 if (c1 >> idx) & 1) for _, l1, _ in cf_decomp]
            if forbid == "C4":
                bad_pairs = [(1 << u) | (1 << v) for i, u, v in bridge_c4s if ((c0 >> i) & 1) and ((c1 >> i) & 1)]
            else:
                bad_br = []
                for fi, (l0, l1, lb) in enumerate(cf_decomp):
                    if bin(c0_parts[fi] | c1_parts[fi]).count("1") == 8:
                        bad_br.append(sum((1 << idx) for _, idx in lb))
            for br in range(256):
                if forbid == "C4":
                    if any((br & bp) == bp for bp in bad_pairs): continue
                else:
                    if any((br & bb) == bb for bb in bad_br): continue
                key = (c1 << 8) | br
                if key in seen: continue
                for em, vm in st0:
                    nc1 = 0; x = c1
                    while x: lsb = x & -x; nc1 |= 1 << em[lsb.bit_length()-1]; x ^= lsb
                    nbr = 0; y = br
                    while y: lsb = y & -y; nbr |= 1 << vm[lsb.bit_length()-1]; y ^= lsb
                    seen.add((nc1 << 8) | nbr)
                fids = [cid0, canon3[c1]]
                ok = True
                for fi, (l0, l1, lb) in enumerate(cf_decomp):
                    sm = c0_parts[fi] | c1_parts[fi] | sum((1 << j) for j, idx in lb if (br >> idx) & 1)
                    fcid = canon3[sm]
                    if fcid < 0: ok = False; break
                    fids.append(fcid)
                if not ok: continue
                m4 = 0
                for i in range(12):
                    if (c0 >> i) & 1: m4 |= 1 << f0_e[i]
                    if (c1 >> i) & 1: m4 |= 1 << f1_e[i]
                for v in range(8):
                    if (br >> v) & 1: m4 |= 1 << bridge_e[v]
                q4_list.append(m4); q4_faces.append(fids)
    N4 = len(q4_list)
    q4_arr = np.array(q4_list, dtype=np.uint32)
    q4_farr = np.array(q4_faces, dtype=np.int16)
    print(f"  Case-1 Q4 reps: Kf={Kf}, Ke={Ke}, |vl|={len(vl)}, N4={N4:,} ({time.time()-ts:.1f}s)", flush=True)

    inv_luts = {}
    for tid, inv_w in q2_to_rep:
        if inv_w not in inv_luts:
            arr = np.zeros(256, dtype=np.int16)
            for x in range(256):
                nx = 0
                for i in range(8):
                    if (x >> i) & 1: nx |= 1 << inv_w[i]
                arr[x] = nx
            inv_luts[inv_w] = arr
    blk_by_tid = {b[0]: bi for bi, b in enumerate(q2_blocks)}
    m2_bi = np.full(16, -1, dtype=np.int8)
    m2_comp = np.full((16, 256), -1, dtype=np.int16)
    for m2 in range(16):
        tid, inv_w = q2_to_rep[m2]
        if tid in blk_by_tid:
            bi = blk_by_tid[tid]; m2_bi[m2] = bi
            w2i = q2_blocks[bi][3]
            r2c = np.full(256, -1, dtype=np.int16)
            for w, idx in w2i.items(): r2c[w] = idx
            m2_comp[m2] = r2c[inv_luts[inv_w]]

    def extract_bits(arr, idxs):
        res = np.zeros(len(arr), dtype=np.int32)
        for j, e in enumerate(idxs):
            res |= (((arr >> np.uint32(e)) & np.uint32(1)).astype(np.int32) << j)
        return res

    tr_bi = np.empty((24, N4), dtype=np.int8)
    tr_ca = np.empty((24, N4), dtype=np.int16)
    tr_cb = np.empty((24, N4), dtype=np.int16)
    for ti, (eC, eA, eB) in enumerate(q4_q2_triples):
        mC = extract_bits(q4_arr, eC); mA = extract_bits(q4_arr, eA); mB = extract_bits(q4_arr, eB)
        tr_bi[ti] = m2_bi[mC]; tr_ca[ti] = m2_comp[mC, mA]; tr_cb[ti] = m2_comp[mC, mB]

    # Precompute (0, 2) pair indices on all N4 Case-1 reps?
    # Better: compute on demand per active set and evaluate vectorized in chunks of 100k!
    p02_eA = [p[0] for p in q4_02_pairs]
    p02_eB = [p[1] for p in q4_02_pairs]

    mid_idx = [i for i in se_sorted if i not in S_flag]
    out_idx = [i for i in range(nc) if i not in S_enum]
    b4_init = v3[q4_farr].mean(axis=1)
    active = set(np.argsort(-b4_init)[:min(1800, N4)].tolist())

    for rnd in range(1, 9):
        act_list = sorted(active); n_act = len(act_list)
        act_arr = q4_arr[act_list]
        F_cnt = np.zeros((n_act, nc))
        for ki, idx in enumerate(act_list):
            for fid in q4_farr[idx]: F_cnt[ki, fid] += 0.125
        Q2_mats = []
        for bi, (tid, nf, wlist, w2i, fpos, st_idx) in enumerate(q2_blocks):
            M = np.zeros((n_act, nf, nf))
            sub_bi = tr_bi[:, act_list]; sub_ca = tr_ca[:, act_list]; sub_cb = tr_cb[:, act_list]
            mask = (sub_bi == bi) & (sub_ca >= 0) & (sub_cb >= 0)
            ts_i, ks_i = np.nonzero(mask); cas = sub_ca[ts_i, ks_i]; cbs = sub_cb[ts_i, ks_i]
            w_sc = 1.0 / (24.0 * len(st_idx))
            for s_row in st_idx: np.add.at(M, (ks_i, s_row[cas], s_row[cbs]), w_sc)
            Q2_mats.append((0.5 * (M + np.transpose(M, (0, 2, 1)))).reshape(n_act, nf * nf))
        # (0, 2) matrix on act_list
        M02 = np.zeros((n_act, nf02, nf02))
        ks_all = np.arange(n_act)
        for eA, eB in q4_02_pairs:
            fa = extract_bits(act_arr, eA); fb = extract_bits(act_arr, eB)
            np.add.at(M02, (ks_all, fa, fb), 1.0 / 384.0)
        M02_flat = (0.5 * (M02 + np.transpose(M02, (0, 2, 1)))).reshape(n_act, nf02 * nf02)

        lam = cp.Variable()
        u_F = cp.Variable(Kf, nonneg=True)
        w_02 = cp.Variable(nf02)  # Unrestricted real vector! Q02[a,b] <= (w_02[a] + w_02[b])/2
        M_flag = cp.Variable(5); M_mid = cp.Variable(); M_out = cp.Variable()
        Q3s = [cp.Variable((nf, nf), PSD=True) for nf, _ in q3_blocks]
        Q02 = cp.Variable((nf02, nf02), PSD=True)
        Q2s = [cp.Variable((b[1], b[1]), PSD=True) for b in q2_blocks]

        B3_expr = dens3.copy()
        for (nf, Mf), Q in zip(q3_blocks, Q3s): B3_expr = B3_expr + Mf @ cp.vec(Q, order="C")
        q4_expr = F_cnt @ B3_expr + M02_flat @ cp.vec(Q02, order="C")
        for M2, Q2 in zip(Q2_mats, Q2s): q4_expr = q4_expr + M2 @ cp.vec(Q2, order="C")

        # Case-2 envelope includes W02_mat @ w_02!
        B3_env = B3_expr + W02_mat @ w_02
        ones02 = np.ones((1, nf02))
        cons = [
            q4_expr <= lam,
            Q02 <= 0.5 * (cp.reshape(w_02, (nf02, 1), order="C") @ ones02 + ones02.T @ cp.reshape(w_02, (1, nf02), order="C")),
            B3_env[out_idx] <= M_out,
        ]
        if mid_idx: cons.append(B3_env[mid_idx] <= M_mid)
        else: cons.append(M_mid == M_out)
        for bi, (tid, nf, wlist, w2i, fpos, st_idx) in enumerate(q2_blocks):
            u_vec = u_F[np.array(fpos)]
            ones = np.ones((1, nf))
            cons.append(Q2s[bi] <= 0.5 * (cp.reshape(u_vec, (nf, 1), order="C") @ ones + ones.T @ cp.reshape(u_vec, (1, nf), order="C")))
        for mf in range(1, 5):
            cons.append(B3_env[sf_sorted] + ((mf - 1) / 6.0) * u_F <= M_flag[mf])
        for mf in range(5):
            for me in range(5 - mf):
                k = 8 - mf - me
                term = (k / 8.0) * M_out
                if mf > 0: term = term + (mf / 8.0) * M_flag[mf]
                if me > 0: term = term + (me / 8.0) * M_mid
                cons.append(term <= lam)

        cp.Problem(cp.Minimize(lam), cons).solve(solver=cp.CLARABEL, verbose=False, max_iter=500)
        b3_val = dens3.copy()
        for (nf, Mf), Q in zip(q3_blocks, Q3s): b3_val += Mf @ Q.value.reshape(-1)
        scores = b3_val[q4_farr].mean(axis=1)
        Q02v = 0.5 * (Q02.value + Q02.value.T) / 384.0
        # Chunked (0,2) scoring over all N4 reps
        CHUNK = 200000
        for s0 in range(0, N4, CHUNK):
            sub = q4_arr[s0:s0+CHUNK]
            acc = np.zeros(len(sub))
            for eA, eB in q4_02_pairs:
                fa = extract_bits(sub, eA); fb = extract_bits(sub, eB)
                acc += Q02v[fa, fb]
            scores[s0:s0+CHUNK] += acc
        for bi, (tid, nf, wlist, w2i, fpos, st_idx) in enumerate(q2_blocks):
            Qv = Q2s[bi].value; tab = np.zeros_like(Qv)
            for s_row in st_idx: tab += Qv[np.ix_(s_row, s_row)]
            tab /= (24.0 * len(st_idx))
            for ti in range(24):
                m = (tr_bi[ti] == bi) & (tr_ca[ti] >= 0) & (tr_cb[ti] >= 0)
                if np.any(m): scores[m] += tab[tr_ca[ti, m], tr_cb[ti, m]]
        max_sc = float(scores.max())
        viol = np.flatnonzero(scores > lam.value + 1e-6)
        print(f"    [Rnd {rnd}] n_act={n_act}, bound<={lam.value:.7f}, max={max_sc:.7f}, viol={len(viol)}, M_out={M_out.value:.5f} ({time.time()-ts:.1f}s)", flush=True)
        if len(viol) == 0 or max_sc - lam.value < 5e-6:
            out_npz = os.path.join(CERT_DIR, f"sdp_{tag}.npz")
            np.savez(out_npz, S_flag=np.array(sf_sorted), S_enum=np.array(se_sorted),
                     u_F=u_F.value, w_02=w_02.value, Q02=Q02.value,
                     **{f"Q3_{i}": Q.value for i, Q in enumerate(Q3s)},
                     **{f"Q2_{b[0]}": Q.value for b, Q in zip(q2_blocks, Q2s)})
            print(f"  ==> SAVED {out_npz}: {tag} <= {max_sc:.7f} (M_out={M_out.value:.5f})", flush=True)
            return max_sc
        active.update(viol[np.argsort(-scores[viol])[:600]].tolist())

solve_problem("c6_in_c4free", "C4", c6_masks3, Kf=30, Ke=40)
solve_problem("c4_in_q3free", "Q3", c4_masks3, Kf=34, Ke=40)
solve_problem("c6_in_q3free", "Q3", c6_masks3, Kf=34, Ke=40)
