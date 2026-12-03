"""
Round all three Cycle 15 Full-Q4 + (0,2)-Envelope Two-Tier SDP solutions
(c6_in_c4free, c4_in_q3free, c6_in_q3free) into exact integer Gram certificates:
  Q_b = (1 / D) * R_b^T R_b   (exact PSD, S = 10^4, D = 10^8),
  L3 = 96, L4 = 768, COMMON_DENOM = 76,800,000,000.

Verifies ALL envelopes ((0,2) and Q2->Q3), all 15 Case-2 tail inequalities,
and ALL Case-1 Q4 orbit representatives in exact integer arithmetic, and
exports certs/cert_<tag>.json.
"""
import itertools, json, math, os, time
from fractions import Fraction
import numpy as np

CERT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "certs")
S_SCALE = 10000
D_SCALE = S_SCALE * S_SCALE
L3 = 96
L4 = 768
COMMON_DENOM = L4 * D_SCALE  # 76,800,000,000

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

def sym_psd_factor_int(Q, scale, eig_tol=1e-7):
    Qs = 0.5 * (Q + Q.T)
    evals, evecs = np.linalg.eigh(Qs)
    keep = evals > eig_tol
    if not np.any(keep):
        return np.zeros((1, Q.shape[0]), dtype=np.int64)
    ev = evals[keep]; U = evecs[:, keep]
    R_int = np.rint((np.sqrt(ev)[:, None] * U.T) * scale).astype(np.int64)
    nz = np.any(R_int != 0, axis=1)
    R_int = R_int[nz]
    return R_int if R_int.shape[0] > 0 else np.zeros((1, Q.shape[0]), dtype=np.int64)

edges2, edges3, edges4 = cube_edges(2), cube_edges(3), cube_edges(4)
e2_idx = {e: i for i, e in enumerate(edges2)}; e2_idx.update({(v,u): i for (u,v), i in list(e2_idx.items())})
e3_idx = {e: i for i, e in enumerate(edges3)}; e3_idx.update({(v,u): i for (u,v), i in list(e3_idx.items())})
e4_idx = {e: i for i, e in enumerate(edges4)}; e4_idx.update({(v,u): i for (u,v), i in list(e4_idx.items())})
autos3 = edge_autos(3)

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

q4_facets = []
for d in range(4):
    rem = [c for c in range(4) if c != d]
    for fix in (0, 1):
        base = fix << d
        vmap = [base | sum((1 << rem[j]) for j in range(3) if (b >> j) & 1) for b in range(8)]
        q4_facets.append(tuple(e4_idx[(vmap[u], vmap[v])] for u, v in edges3))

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

q3_02_squares = [q2_oriented_edges(v0, cA[0], cA[1], e3_idx) for v0 in range(8) for cA in itertools.permutations(range(3), 2)]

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
cf_decomp = [
    ([(j, f0_map[e]) for j, e in enumerate(cf) if e in f0_map],
     [(j, f1_map[e]) for j, e in enumerate(cf) if e in f1_map],
     [(j, br_map[e]) for j, e in enumerate(cf) if e in br_map])
    for cf in cross_f
]

def round_one(tag, forbid, target_masks):
    t0 = time.time()
    npz_path = os.path.join(CERT_DIR, f"sdp_{tag}.npz")
    out_path = os.path.join(CERT_DIR, f"cert_{tag}.json")
    data = np.load(npz_path)

    valid3 = []
    for c in range(4096):
        if forbid == "C4" and any((c & m) == m for m in c4_masks3): continue
        if forbid == "Q3" and c == 4095: continue
        valid3.append(c)
    canon3 = [-1] * 4096; reps3 = []
    for c in valid3:
        if canon3[c] != -1: continue
        cid = len(reps3); reps3.append(c)
        for mp in autos3:
            nc = 0; x = c
            while x: lsb = x & -x; nc |= 1 << mp[lsb.bit_length()-1]; x ^= lsb
            canon3[nc] = cid
    nc = len(reps3)
    n_target = len(target_masks)
    assert L3 % n_target == 0
    mult_dens = L3 // n_target

    # Exact Q3 blocks: (0,1) + (1,2) t=0,1 (each has raw denom 48, symmetrized 96 = L3!)
    R3_list = [sym_psd_factor_int(data[f"Q3_{i}"], S_SCALE) for i in range(3)]
    Q3_ints = [R.T @ R for R in R3_list]

    # Exact integer B3_num[hid] (denominator L3 * D_SCALE)
    B3_num = [sum(1 for m in target_masks if (c & m) == m) * mult_dens * D_SCALE for c in reps3]
    # (0, 1)
    Q01 = Q3_ints[0]
    for v0 in range(8):
        for cA, cB in itertools.permutations(range(3), 2):
            eA = e3_idx[(v0, v0^(1<<cA))]; eB = e3_idx[(v0, v0^(1<<cB))]
            for hid, Hc in enumerate(reps3):
                a = (Hc >> eA) & 1; b = (Hc >> eB) & 1
                B3_num[hid] += int(Q01[a, b]) + int(Q01[b, a])
    # (1, 2) t in {0, 1}
    for t in (0, 1):
        Q12 = Q3_ints[1 + t]
        for v0 in range(8):
            for cS in range(3):
                eS = e3_idx[(v0, v0^(1<<cS))]
                rem = [c for c in range(3) if c != cS]
                for cA, cB in itertools.permutations(rem, 2):
                    esA = (e3_idx[(v0, v0^(1<<cA))], e3_idx[(v0^(1<<cS), v0^(1<<cS)^(1<<cA))], e3_idx[(v0^(1<<cA), v0^(1<<cS)^(1<<cA))])
                    esB = (e3_idx[(v0, v0^(1<<cB))], e3_idx[(v0^(1<<cS), v0^(1<<cS)^(1<<cB))], e3_idx[(v0^(1<<cB), v0^(1<<cS)^(1<<cB))])
                    for hid, Hc in enumerate(reps3):
                        if ((Hc >> eS) & 1) != t: continue
                        fa = ((Hc>>esA[0])&1) | (((Hc>>esA[1])&1)<<1) | (((Hc>>esA[2])&1)<<2)
                        fb = ((Hc>>esB[0])&1) | (((Hc>>esB[1])&1)<<1) | (((Hc>>esB[2])&1)<<2)
                        B3_num[hid] += int(Q12[fa, fb]) + int(Q12[fb, fa])

    # Round (0, 2) block and its exact integer envelope w_02_int (scaled by D_SCALE)
    nf02 = 15 if forbid == "C4" else 16
    R02 = sym_psd_factor_int(data["Q02"], S_SCALE)
    Q02_int = R02.T @ R02
    w_02_int = [int(math.ceil(float(x) * D_SCALE)) for x in data["w_02"]]
    rep02 = 0
    for a in range(nf02):
        for b in range(a, nf02):
            lhs = 2 * int(Q02_int[a, b]); rhs = w_02_int[a] + w_02_int[b]
            if lhs > rhs:
                diff = lhs - rhs
                if a == b: w_02_int[a] += (diff + 1) // 2
                else:
                    ia = (diff + 1) // 2; w_02_int[a] += ia; w_02_int[b] += (diff - ia)
                rep02 += 1
    for a in range(nf02):
        for b in range(a, nf02):
            assert 2 * int(Q02_int[a, b]) <= w_02_int[a] + w_02_int[b]

    # Per-facet W02_num[hid] (denominator L3 * D_SCALE = 96 * D_SCALE; 48 squares -> mult 2!)
    W02_num = [0] * nc
    for hid, Hc in enumerate(reps3):
        acc = 0
        for es in q3_02_squares:
            f = ((Hc>>es[0])&1) | (((Hc>>es[1])&1)<<1) | (((Hc>>es[2])&1)<<2) | (((Hc>>es[3])&1)<<3)
            acc += w_02_int[f]
        W02_num[hid] = 2 * acc
    B3_env_num = [B3_num[i] + W02_num[i] for i in range(nc)]

    # S_flag, S_enum, Q2 -> Q3 blocks
    S_flag = [int(x) for x in data["S_flag"].tolist()]
    S_enum = [int(x) for x in data["S_enum"].tolist()]
    S_flag_set = set(S_flag); S_enum_set = set(S_enum)
    q3_to_sf = {fid: pos for pos, fid in enumerate(S_flag)}

    q2_blocks = []; R2_dict = {}; Q2_ints = {}
    for tid, rep in enumerate(q2_reps):
        if forbid == "C4" and rep == 15: continue
        wlist = [w for w in range(256) if canon3[make_q3_from_q2_wing(rep, w)] in S_flag_set]
        if len(wlist) <= 1: continue
        w2i = {w: idx for idx, w in enumerate(wlist)}
        fpos = [q3_to_sf[canon3[make_q3_from_q2_wing(rep, w)]] for w in wlist]
        st_idx = [[w2i[sum((1 << wm[i]) for i in range(8) if (w >> i) & 1)] for w in wlist] for wm in q2_stabs_w[tid]]
        R_int = sym_psd_factor_int(data[f"Q2_{tid}"], S_SCALE)
        Q_int = R_int.T @ R_int
        R2_dict[tid] = R_int; Q2_ints[tid] = Q_int
        q2_blocks.append((tid, len(wlist), wlist, w2i, fpos, st_idx))

    u_F_int = [max(0, int(math.ceil(float(x) * D_SCALE))) for x in data["u_F"]]
    rep_u = 0
    for tid, nf, wlist, w2i, fpos, st_idx in q2_blocks:
        Q_int = Q2_ints[tid]
        for a in range(nf):
            pa = fpos[a]
            for b in range(a, nf):
                pb = fpos[b]
                lhs = 2 * int(Q_int[a, b]); rhs = u_F_int[pa] + u_F_int[pb]
                if lhs > rhs:
                    diff = lhs - rhs
                    if pa == pb: u_F_int[pa] += (diff + 1) // 2
                    else:
                        ia = (diff + 1) // 2; u_F_int[pa] += ia; u_F_int[pb] += (diff - ia)
                    rep_u += 1
    env_checks = 0
    for tid, nf, wlist, w2i, fpos, st_idx in q2_blocks:
        Q_int = Q2_ints[tid]
        for a in range(nf):
            for b in range(a, nf):
                assert 2 * int(Q_int[a, b]) <= u_F_int[fpos[a]] + u_F_int[fpos[b]]
                env_checks += 1

    # Case-2 tails (15 pairs mf + me <= 4, k = 8 - mf - me >= 4)
    # B3_env has denom L3 * D; (mf-1)/6 * u_F has denom 6 * D -> * (L3 // 6) = 16!
    assert L3 // 6 == 16
    mid_idx = [i for i in S_enum if i not in S_flag_set]
    out_idx = [i for i in range(nc) if i not in S_enum_set]
    M_out_num = max(B3_env_num[i] for i in out_idx)
    M_mid_num = max(B3_env_num[i] for i in mid_idx) if mid_idx else M_out_num
    M_flag_num = {mf: max(B3_env_num[S_flag[p]] + (mf - 1) * 16 * u_F_int[p] for p in range(len(S_flag))) for mf in range(1, 5)}

    max_tail_num = -1; worst_tail = None
    for mf in range(5):
        for me in range(5 - mf):
            k = 8 - mf - me
            val = k * M_out_num + (mf * M_flag_num[mf] if mf > 0 else 0) + me * M_mid_num
            if val > max_tail_num:
                max_tail_num = val; worst_tail = (mf, me, k)

    # Exact integer Case-1 evaluation using numpy int64 (ZERO floats!) for speed, then verify in pure Python!
    # Wait: max entry in Q is ~10^9, * 768 ~ 10^12 << 9*10^18 (int64 safe! Still double-checked in pure Python in verify_zero_float.py!)
    vl = [c for c in valid3 if canon3[c] in S_enum_set]
    q4_list = []; q4_faces = []
    for cid0 in S_enum:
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
                bad_br = [sum((1 << idx) for _, idx in lb) for fi, (_, _, lb) in enumerate(cf_decomp) if bin(c0_parts[fi] | c1_parts[fi]).count("1") == 8]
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

    # Exact int64 scoring over COMMON_DENOM = L4 * D_SCALE = 768 * 10^8
    b3_np = np.array(B3_num, dtype=np.int64)
    scores = b3_np[q4_farr].sum(axis=1, dtype=np.int64)  # denom 8 * L3 * D = L4 * D

    # Add (0, 2): Q02_int[fa, fb] + Q02_int[fb, fa] = 2 * Q02_int[fa, fb] (denom 2 * 384 * D = 768 * D = L4 * D!)
    Q02_2 = 2 * Q02_int.astype(np.int64)
    def extract_bits(arr, idxs):
        res = np.zeros(len(arr), dtype=np.int32)
        for j, e in enumerate(idxs):
            res |= (((arr >> np.uint32(e)) & np.uint32(1)).astype(np.int32) << j)
        return res

    CHUNK = 250000
    for s0 in range(0, N4, CHUNK):
        sub = q4_arr[s0:s0+CHUNK]
        acc = np.zeros(len(sub), dtype=np.int64)
        for eA, eB in q4_02_pairs:
            fa = extract_bits(sub, eA); fb = extract_bits(sub, eB)
            acc += Q02_2[fa, fb]
        scores[s0:s0+CHUNK] += acc

    # Add Q2 -> Q3: mult_q2 = L4 // (24 * |Stab|)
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
    tab_list = []
    for bi, (tid, nf, wlist, w2i, fpos, st_idx) in enumerate(q2_blocks):
        assert L4 % (24 * len(st_idx)) == 0
        mult_q2 = L4 // (24 * len(st_idx))
        Q_int = Q2_ints[tid].astype(np.int64)
        tab = np.zeros((nf, nf), dtype=np.int64)
        for sr in st_idx:
            sr_np = np.array(sr, dtype=np.int32)
            tab += Q_int[np.ix_(sr_np, sr_np)]
        tab *= mult_q2
        tab_list.append(tab)
    for m2 in range(16):
        tid, inv_w = q2_to_rep[m2]
        if tid in blk_by_tid:
            bi = blk_by_tid[tid]; m2_bi[m2] = bi
            w2i = q2_blocks[bi][3]
            r2c = np.full(256, -1, dtype=np.int16)
            for w, idx in w2i.items(): r2c[w] = idx
            m2_comp[m2] = r2c[inv_luts[inv_w]]

    for eC, eA, eB in q4_q2_triples:
        mC = extract_bits(q4_arr, eC); mA = extract_bits(q4_arr, eA); mB = extract_bits(q4_arr, eB)
        bis = m2_bi[mC]; cas = m2_comp[mC, mA]; cbs = m2_comp[mC, mB]
        for bi in range(len(q2_blocks)):
            m = (bis == bi) & (cas >= 0) & (cbs >= 0)
            if np.any(m):
                scores[m] += tab_list[bi][cas[m], cbs[m]]

    max_case1_num = int(scores.max())
    lam0_num = max(max_case1_num, max_tail_num)
    lam0 = Fraction(lam0_num, COMMON_DENOM)

    # Exact finite-n error constants K01, K12, K02, K23 (max diagonal of Q_int / D_SCALE)
    K01_int = max(int(Q3_ints[0][i, i]) for i in range(2))
    K12_int = max(max(int(Q3_ints[1 + t][i, i]) for i in range(8)) for t in (0, 1))
    K02_int = max(int(Q02_int[i, i]) for i in range(nf02))
    K23_int = max(max(int(Q2_ints[tid][i, i]) for i in range(nf)) for tid, nf, *_ in q2_blocks)

    cert = {
        "problem": tag,
        "forbid": forbid,
        "n_target_in_Q3": n_target,
        "scale_S": S_SCALE,
        "scale_D": D_SCALE,
        "L3": L3,
        "L4": L4,
        "common_denom": COMMON_DENOM,
        "n_q3_classes": nc,
        "n_case1_reps": N4,
        "S_flag": S_flag,
        "S_enum": S_enum,
        "w_02_int": w_02_int,
        "u_F_int": u_F_int,
        "q3_blocks": [
            {"s": 0, "m": 1, "type_mask": 0, "nf": 2, "R_int": R3_list[0].tolist()},
            {"s": 1, "m": 2, "type_mask": 0, "nf": 8, "R_int": R3_list[1].tolist()},
            {"s": 1, "m": 2, "type_mask": 1, "nf": 8, "R_int": R3_list[2].tolist()},
        ],
        "q02_block": {"nf": nf02, "R_int": R02.tolist()},
        "q2_blocks": [
            {
                "tid": tid, "type_mask": q2_reps[tid], "nf": nf,
                "stab_order": len(st_idx), "mult_L4": L4 // (24 * len(st_idx)),
                "R_int": R2_dict[tid].tolist(),
            }
            for tid, nf, wlist, w2i, fpos, st_idx in q2_blocks
        ],
        "summary": {
            "M_out_num_L3D": M_out_num,
            "M_mid_num_L3D": M_mid_num,
            "M_flag_num_L3D": {str(k): v for k, v in M_flag_num.items()},
            "max_case1_num": max_case1_num,
            "max_tail_num": max_tail_num,
            "worst_tail_mf_me_k": list(worst_tail),
            "lambda0_num": lam0.numerator,
            "lambda0_den": lam0.denominator,
            "K01_int": K01_int,
            "K12_int": K12_int,
            "K02_int": K02_int,
            "K23_int": K23_int,
        },
    }
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(cert, f, separators=(",", ":"))
    sz = os.path.getsize(out_path)
    print(f"[{tag}] DONE in {time.time()-t0:.1f}s | N4={N4:,} | env={env_checks} (rep02={rep02}, rep_u={rep_u}) | {sz:,} bytes", flush=True)
    print(f"  max_case1 = {max_case1_num/COMMON_DENOM:.10f}, max_tail = {max_tail_num/COMMON_DENOM:.10f} at {worst_tail}", flush=True)
    print(f"  EXACT lambda0 = {lam0.numerator}/{lam0.denominator} = {float(lam0):.12f}", flush=True)
    print(f"  K01={K01_int/D_SCALE:.6f}, K12={K12_int/D_SCALE:.6f}, K02={K02_int/D_SCALE:.6f}, K23={K23_int/D_SCALE:.6f}", flush=True)

for tag, forbid, tmasks in [
    ("c6_in_c4free", "C4", c6_masks3),
    ("c4_in_q3free", "Q3", c4_masks3),
    ("c6_in_q3free", "Q3", c6_masks3),
]:
    round_one(tag, forbid, tmasks)
