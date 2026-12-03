"""
Primary zero-float pure-stdlib verifier for all three Cycle 15 generalized
hypercube Turan certificates:
  1. certs/cert_c6_in_c4free.json  (delta(Q_n, C_6, C_4))
  2. certs/cert_c4_in_q3free.json  (delta(Q_n, C_4, Q_3))
  3. certs/cert_c6_in_q3free.json  (delta(Q_n, C_6, Q_3))

Built-in AST audit enforces zero float literals, zero float()/round() calls,
zero truediv '/', and pure Python standard library imports only.
"""
import ast
import hashlib
import itertools
import json
import os
import time
from fractions import Fraction


def ast_audit_zero_float(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=filepath)
    violations = []
    banned = {"numpy", "scipy", "cvxpy", "math", "cmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    violations.append(f"L{node.lineno}: banned import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] in banned:
                violations.append(f"L{node.lineno}: banned from-import {node.module}")
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"L{node.lineno}: float/complex literal")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"L{node.lineno}: truediv '/' forbidden")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(f"L{node.lineno}: '/=' forbidden")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in {"float", "complex", "round"}:
                violations.append(f"L{node.lineno}: call to {node.func.id}() forbidden")
    return violations


def frac_to_dec(fr, digits=12):
    sign = "-" if fr < 0 else ""
    a = abs(fr)
    n, d = a.numerator, a.denominator
    whole = n // d
    rem = n % d
    frac_part = (rem * (10 ** digits)) // d
    return f"{sign}{whole}.{frac_part:0{digits}d}"


def cube_edges(d):
    edges = []
    for v in range(1 << d):
        for b in range(d):
            if not ((v >> b) & 1):
                edges.append((v, v | (1 << b)))
    return edges


def gram_int(R):
    r = len(R)
    nf = len(R[0])
    for row in R:
        assert len(row) == nf
        for x in row:
            assert type(x) is int
    Q = [[0] * nf for _ in range(nf)]
    for i in range(nf):
        for j in range(i, nf):
            s = 0
            for k in range(r):
                s += R[k][i] * R[k][j]
            Q[i][j] = s
            Q[j][i] = s
    return Q


def q2_oriented_edges(v0, c0, c1, eidx):
    v1 = v0 ^ (1 << c0)
    v2 = v0 ^ (1 << c1)
    v3 = v1 ^ (1 << c1)
    return (eidx[(v0, v1)], eidx[(v0, v2)], eidx[(v1, v3)], eidx[(v2, v3)])


def main():
    t_all = time.monotonic_ns()
    here = os.path.abspath(__file__)
    viols = ast_audit_zero_float(here)
    assert not viols, f"AST audit FAILED: {viols}"
    print("[AST] verify_zero_float.py: 0 float/truediv/banned-import violations.")

    edges2, edges3, edges4 = cube_edges(2), cube_edges(3), cube_edges(4)
    e2_idx = {e: i for i, e in enumerate(edges2)}
    e2_idx.update({(v, u): i for (u, v), i in list(e2_idx.items())})
    e3_idx = {e: i for i, e in enumerate(edges3)}
    e3_idx.update({(v, u): i for (u, v), i in list(e3_idx.items())})
    e4_idx = {e: i for i, e in enumerate(edges4)}
    e4_idx.update({(v, u): i for (u, v), i in list(e4_idx.items())})

    v_e_autos3 = []
    for mask in range(8):
        for perm in itertools.permutations(range(3)):
            vm = tuple(sum((1 << i) for i in range(3) if (v >> perm[i]) & 1) ^ mask for v in range(8))
            em = tuple(e3_idx[(vm[u], vm[v])] for u, v in edges3)
            v_e_autos3.append((em, vm))
    autos3 = [em for em, _ in v_e_autos3]

    c4_masks3 = []
    for cs in itertools.combinations(range(3), 2):
        rem = [c for c in range(3) if c not in cs][0]
        for fix in (0, 1):
            base = fix << rem
            vs = [base, base | (1 << cs[0]), base | (1 << cs[0]) | (1 << cs[1]), base | (1 << cs[1])]
            c4_masks3.append(sum(1 << e3_idx[(vs[i], vs[(i + 1) % 4])] for i in range(4)))

    adj3 = [[] for _ in range(8)]
    for u, v in edges3:
        adj3[u].append(v)
        adj3[v].append(u)
    c6_masks3 = sorted({
        sum(1 << e3_idx[(p[i], p[(i + 1) % 6])] for i in range(6))
        for p in itertools.permutations(range(8), 6)
        if p[0] == min(p) and p[1] < p[5] and all(p[(i + 1) % 6] in adj3[p[i]] for i in range(6))
    })
    assert len(c4_masks3) == 6 and len(c6_masks3) == 16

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
    assert len(q4_q2_triples) == 24

    # 3 unordered coordinate splits of {0,1,2,3} into pairs (a0<a1, b0<b1) -> 16*3 = 48 base-split pairs
    # Swapping c0 <-> c1 swaps bits 0<->1 and 2<->3 of the 4-bit oriented Q2 mask!
    swap4 = [
        ((f & 1) << 1) | ((f & 2) >> 1) | ((f & 4) << 1) | ((f & 8) >> 1)
        for f in range(16)
    ]
    splits = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    q4_02_base_pairs = []
    for v0 in range(16):
        for (a0, a1), (b0, b1) in splits:
            q4_02_base_pairs.append(
                (q2_oriented_edges(v0, a0, a1, e4_idx), q2_oriented_edges(v0, b0, b1, e4_idx))
            )
    assert len(q4_02_base_pairs) == 48

    q3_02_squares = [
        q2_oriented_edges(v0, cA[0], cA[1], e3_idx)
        for v0 in range(8)
        for cA in itertools.permutations(range(3), 2)
    ]

    def make_q3_from_q2_wing(m2, w8):
        m3 = 0
        for i, (u, v) in enumerate(edges2):
            if (m2 >> i) & 1:
                m3 |= 1 << e3_idx[(u, v)]
            if (w8 >> i) & 1:
                m3 |= 1 << e3_idx[(u + 4, v + 4)]
        for v in range(4):
            if (w8 >> (4 + v)) & 1:
                m3 |= 1 << e3_idx[(v, v + 4)]
        return m3

    q2_full_autos = []
    for mask2 in range(4):
        for perm2 in itertools.permutations(range(2)):
            vmap = tuple(sum((1 << i) for i in range(2) if (v >> perm2[i]) & 1) ^ mask2 for v in range(4))
            emap = tuple(e2_idx[(vmap[u], vmap[v])] for u, v in edges2)
            wmap = emap + tuple(4 + vmap[v] for v in range(4))
            q2_full_autos.append((emap, wmap))

    q2_reps = []
    q2_to_rep = [None] * 16
    for c in range(16):
        if q2_to_rep[c] is not None:
            continue
        tid = len(q2_reps)
        q2_reps.append(c)
        for emap, wmap in q2_full_autos:
            nc = sum((1 << emap[i]) for i in range(4) if (c >> i) & 1)
            if q2_to_rep[nc] is None:
                inv_w = [0] * 8
                for i in range(8):
                    inv_w[wmap[i]] = i
                q2_to_rep[nc] = (tid, tuple(inv_w))
    q2_stabs_w = [
        [wmap for emap, wmap in q2_full_autos if sum((1 << emap[i]) for i in range(4) if (rep >> i) & 1) == rep]
        for rep in q2_reps
    ]
    inv_luts = {}
    for _, inv_w in q2_to_rep:
        if inv_w not in inv_luts:
            arr = [0] * 256
            for x in range(256):
                nx = 0
                for i in range(8):
                    if (x >> i) & 1:
                        nx |= 1 << inv_w[i]
                arr[x] = nx
            inv_luts[inv_w] = arr

    f0_e = q4_facets[6]
    f1_e = q4_facets[7]
    bridge_e = tuple(e4_idx[(v, v + 8)] for v in range(8))
    cross_f = q4_facets[:6]
    bridge_c4s = [(i, u, v) for i, (u, v) in enumerate(edges3)]
    f0_map = {e: i for i, e in enumerate(f0_e)}
    f1_map = {e: i for i, e in enumerate(f1_e)}
    br_map = {e: i for i, e in enumerate(bridge_e)}
    cf_decomp = [
        (
            [(j, f0_map[e]) for j, e in enumerate(cf) if e in f0_map],
            [(j, f1_map[e]) for j, e in enumerate(cf) if e in f1_map],
            [(j, br_map[e]) for j, e in enumerate(cf) if e in br_map],
        )
        for cf in cross_f
    ]

    repo_root = os.path.dirname(os.path.dirname(here))
    specs = [
        ("c6_in_c4free", "C4", c6_masks3),
        ("c4_in_q3free", "Q3", c4_masks3),
        ("c6_in_q3free", "Q3", c6_masks3),
    ]

    for tag, forbid, target_masks in specs:
        t0 = time.monotonic_ns()
        cert_path = os.path.join(repo_root, "certs", f"cert_{tag}.json")
        raw = open(cert_path, "rb").read()
        sha_hex = hashlib.sha256(raw).hexdigest()
        cert = json.loads(raw.decode("utf-8"))
        print(f"\n[CERT] {tag}: {len(raw):,} bytes, SHA-256={sha_hex}")

        S_scale = cert["scale_S"]
        D_scale = cert["scale_D"]
        L3 = cert["L3"]
        L4 = cert["L4"]
        COMMON_DENOM = cert["common_denom"]
        assert D_scale == S_scale * S_scale and L3 == 96 and L4 == 768 and COMMON_DENOM == L4 * D_scale
        assert cert["forbid"] == forbid and cert["n_target_in_Q3"] == len(target_masks)

        valid3 = []
        for c in range(4096):
            if forbid == "C4" and any((c & m) == m for m in c4_masks3):
                continue
            if forbid == "Q3" and c == 4095:
                continue
            valid3.append(c)
        canon3 = [-1] * 4096
        reps3 = []
        for c in valid3:
            if canon3[c] != -1:
                continue
            cid = len(reps3)
            reps3.append(c)
            for mp in autos3:
                nc = 0
                x = c
                while x:
                    lsb = x & -x
                    nc |= 1 << mp[lsb.bit_length() - 1]
                    x ^= lsb
                canon3[nc] = cid
        nc = len(reps3)
        assert nc == cert["n_q3_classes"]

        # Q3 blocks
        Q3_ints = [gram_int(blk["R_int"]) for blk in cert["q3_blocks"]]
        assert len(Q3_ints) == 3
        mult_dens = L3 // len(target_masks)
        B3_num = [sum(1 for m in target_masks if (c & m) == m) * mult_dens * D_scale for c in reps3]
        Q01 = Q3_ints[0]
        for v0 in range(8):
            for cA, cB in itertools.permutations(range(3), 2):
                eA = e3_idx[(v0, v0 ^ (1 << cA))]
                eB = e3_idx[(v0, v0 ^ (1 << cB))]
                for hid, Hc in enumerate(reps3):
                    a = (Hc >> eA) & 1
                    b = (Hc >> eB) & 1
                    B3_num[hid] += Q01[a][b] + Q01[b][a]
        for t in (0, 1):
            Q12 = Q3_ints[1 + t]
            for v0 in range(8):
                for cS in range(3):
                    eS = e3_idx[(v0, v0 ^ (1 << cS))]
                    rem = [c for c in range(3) if c != cS]
                    for cA, cB in itertools.permutations(rem, 2):
                        esA = (
                            e3_idx[(v0, v0 ^ (1 << cA))],
                            e3_idx[(v0 ^ (1 << cS), v0 ^ (1 << cS) ^ (1 << cA))],
                            e3_idx[(v0 ^ (1 << cA), v0 ^ (1 << cS) ^ (1 << cA))],
                        )
                        esB = (
                            e3_idx[(v0, v0 ^ (1 << cB))],
                            e3_idx[(v0 ^ (1 << cS), v0 ^ (1 << cS) ^ (1 << cB))],
                            e3_idx[(v0 ^ (1 << cB), v0 ^ (1 << cS) ^ (1 << cB))],
                        )
                        for hid, Hc in enumerate(reps3):
                            if ((Hc >> eS) & 1) != t:
                                continue
                            fa = ((Hc >> esA[0]) & 1) | (((Hc >> esA[1]) & 1) << 1) | (((Hc >> esA[2]) & 1) << 2)
                            fb = ((Hc >> esB[0]) & 1) | (((Hc >> esB[1]) & 1) << 1) | (((Hc >> esB[2]) & 1) << 2)
                            B3_num[hid] += Q12[fa][fb] + Q12[fb][fa]

        # (0, 2) block & envelope w_02_int
        nf02 = 15 if forbid == "C4" else 16
        assert cert["q02_block"]["nf"] == nf02
        Q02_int = gram_int(cert["q02_block"]["R_int"])
        w_02_int = cert["w_02_int"]
        assert len(w_02_int) == nf02 and all(type(x) is int for x in w_02_int)
        env02 = 0
        for a in range(nf02):
            for b in range(a, nf02):
                assert 2 * Q02_int[a][b] <= w_02_int[a] + w_02_int[b]
                env02 += 1
        # Exact 8-way orbit-summed (0,2) table per unordered split {A, B}:
        # Summing 2*Q02[fA, fB] over 2 orderings of A x 2 orderings of B x 2 swaps (A<->B) = 8 terms:
        # Since Q02 is symmetric, swap(A<->B) gives factor 2 -> total 4 * (Q[a,b] + Q[sa,b] + Q[a,sb] + Q[sa,sb])!
        Q02_split = [[0] * nf02 for _ in range(nf02)]
        for a in range(nf02):
            sa = swap4[a]
            for b in range(nf02):
                sb = swap4[b]
                Q02_split[a][b] = 4 * (Q02_int[a][b] + Q02_int[sa][b] + Q02_int[a][sb] + Q02_int[sa][sb])

        W02_num = [0] * nc
        for hid, Hc in enumerate(reps3):
            acc = 0
            for es in q3_02_squares:
                f = ((Hc >> es[0]) & 1) | (((Hc >> es[1]) & 1) << 1) | (((Hc >> es[2]) & 1) << 2) | (((Hc >> es[3]) & 1) << 3)
                acc += w_02_int[f]
            W02_num[hid] = 2 * acc
        B3_env_num = [B3_num[i] + W02_num[i] for i in range(nc)]

        # S_flag, S_enum, Q2 -> Q3 blocks & envelopes
        S_flag = cert["S_flag"]
        S_enum = cert["S_enum"]
        u_F_int = cert["u_F_int"]
        assert S_flag == sorted(set(S_flag)) and S_enum == sorted(set(S_enum))
        S_flag_set = set(S_flag)
        S_enum_set = set(S_enum)
        assert S_flag_set.issubset(S_enum_set)
        assert len(u_F_int) == len(S_flag) and all(type(x) is int and x >= 0 for x in u_F_int)
        q3_to_sf = {fid: pos for pos, fid in enumerate(S_flag)}

        q2_data = []
        env_q2 = 0
        K23_int = 0
        for blk in cert["q2_blocks"]:
            tid = blk["tid"]
            rep = q2_reps[tid]
            assert blk["type_mask"] == rep
            wlist = [w for w in range(256) if canon3[make_q3_from_q2_wing(rep, w)] in S_flag_set]
            nf = len(wlist)
            assert blk["nf"] == nf
            w2i = {w: idx for idx, w in enumerate(wlist)}
            fpos = [q3_to_sf[canon3[make_q3_from_q2_wing(rep, w)]] for w in wlist]
            st = q2_stabs_w[tid]
            assert blk["stab_order"] == len(st) and L4 % (24 * len(st)) == 0
            mult_q2 = L4 // (24 * len(st))
            assert blk["mult_L4"] == mult_q2
            st_idx = [[w2i[sum((1 << wm[i]) for i in range(8) if (w >> i) & 1)] for w in wlist] for wm in st]
            Q_int = gram_int(blk["R_int"])
            dmax = max(Q_int[i][i] for i in range(nf))
            if dmax > K23_int:
                K23_int = dmax
            for a in range(nf):
                pa = fpos[a]
                for b in range(a, nf):
                    pb = fpos[b]
                    assert 2 * Q_int[a][b] <= u_F_int[pa] + u_F_int[pb]
                    env_q2 += 1
            tab = [[mult_q2 * sum(Q_int[sr[a]][sr[b]] for sr in st_idx) for b in range(nf)] for a in range(nf)]
            q2_data.append((tid, nf, w2i, tab))

        # Case-2 tails (15 pairs mf + me <= 4)
        mid_idx = [i for i in S_enum if i not in S_flag_set]
        out_idx = [i for i in range(nc) if i not in S_enum_set]
        M_out_num = max(B3_env_num[i] for i in out_idx)
        M_mid_num = max(B3_env_num[i] for i in mid_idx) if mid_idx else M_out_num
        M_flag_num = {
            mf: max(B3_env_num[S_flag[p]] + (mf - 1) * 16 * u_F_int[p] for p in range(len(S_flag)))
            for mf in range(1, 5)
        }
        max_tail_num = -1
        worst_tail = None
        tail_cnt = 0
        for mf in range(5):
            for me in range(5 - mf):
                k = 8 - mf - me
                val = k * M_out_num + (mf * M_flag_num[mf] if mf > 0 else 0) + me * M_mid_num
                tail_cnt += 1
                if val > max_tail_num:
                    max_tail_num = val
                    worst_tail = (mf, me, k)
        assert tail_cnt == 15

        # Case-1 exact integer evaluation
        blk_by_tid = {b[0]: bi for bi, b in enumerate(q2_data)}
        m2_bi = [-1] * 16
        m2_comp = [[-1] * 256 for _ in range(16)]
        for m2 in range(16):
            tid, inv_w = q2_to_rep[m2]
            if tid in blk_by_tid:
                bi = blk_by_tid[tid]
                m2_bi[m2] = bi
                w2i = q2_data[bi][2]
                lut = inv_luts[inv_w]
                m2_comp[m2] = [w2i.get(lut[x], -1) for x in range(256)]
        tabs = [b[3] for b in q2_data]

        vl = [c for c in valid3 if canon3[c] in S_enum_set]
        max_case1_num = -1
        n_case1 = 0
        for cid0 in S_enum:
            c0 = reps3[cid0]
            st0 = [(em, vm) for em, vm in v_e_autos3 if sum((1 << em[i]) for i in range(12) if (c0 >> i) & 1) == c0]
            c0_parts = [sum((1 << j) for j, idx in l0 if (c0 >> idx) & 1) for l0, _, _ in cf_decomp]
            m4_c0 = 0
            for i in range(12):
                if (c0 >> i) & 1:
                    m4_c0 |= 1 << f0_e[i]
            b3_c0 = B3_num[cid0]
            seen = set()
            for c1 in vl:
                cid1 = canon3[c1]
                if cid1 < cid0:
                    continue
                c1_parts = [sum((1 << j) for j, idx in l1 if (c1 >> idx) & 1) for _, l1, _ in cf_decomp]
                if forbid == "C4":
                    bad_pairs = [(1 << u) | (1 << v) for i, u, v in bridge_c4s if ((c0 >> i) & 1) and ((c1 >> i) & 1)]
                else:
                    bad_br = [
                        sum((1 << idx) for _, idx in lb)
                        for fi, (_, _, lb) in enumerate(cf_decomp)
                        if bin(c0_parts[fi] | c1_parts[fi]).count("1") == 8
                    ]
                m4_c01 = m4_c0
                for i in range(12):
                    if (c1 >> i) & 1:
                        m4_c01 |= 1 << f1_e[i]
                b3_c01 = b3_c0 + B3_num[cid1]
                for br in range(256):
                    if forbid == "C4":
                        if any((br & bp) == bp for bp in bad_pairs):
                            continue
                    else:
                        if any((br & bb) == bb for bb in bad_br):
                            continue
                    key = (c1 << 8) | br
                    if key in seen:
                        continue
                    for em, vm in st0:
                        nc1 = 0
                        x = c1
                        while x:
                            lsb = x & -x
                            nc1 |= 1 << em[lsb.bit_length() - 1]
                            x ^= lsb
                        nbr = 0
                        y = br
                        while y:
                            lsb = y & -y
                            nbr |= 1 << vm[lsb.bit_length() - 1]
                            y ^= lsb
                        seen.add((nc1 << 8) | nbr)
                    sc = b3_c01
                    ok = True
                    for fi in range(6):
                        sm = c0_parts[fi] | c1_parts[fi]
                        for j, idx in cf_decomp[fi][2]:
                            if (br >> idx) & 1:
                                sm |= 1 << j
                        fcid = canon3[sm]
                        if fcid < 0:
                            ok = False
                            break
                        sc += B3_num[fcid]
                    if not ok:
                        continue
                    n_case1 += 1
                    m4 = m4_c01
                    for v in range(8):
                        if (br >> v) & 1:
                            m4 |= 1 << bridge_e[v]
                    # 48 (0, 2) base-split pairs
                    for (a0, a1, a2, a3), (b0, b1, b2, b3) in q4_02_base_pairs:
                        fa = ((m4 >> a0) & 1) | (((m4 >> a1) & 1) << 1) | (((m4 >> a2) & 1) << 2) | (((m4 >> a3) & 1) << 3)
                        fb = ((m4 >> b0) & 1) | (((m4 >> b1) & 1) << 1) | (((m4 >> b2) & 1) << 2) | (((m4 >> b3) & 1) << 3)
                        sc += Q02_split[fa][fb]
                    # 24 Q2 -> Q3 triples
                    for eC, eA, eB in q4_q2_triples:
                        mC = ((m4 >> eC[0]) & 1) | (((m4 >> eC[1]) & 1) << 1) | (((m4 >> eC[2]) & 1) << 2) | (((m4 >> eC[3]) & 1) << 3)
                        bi = m2_bi[mC]
                        if bi < 0:
                            continue
                        mA = (
                            ((m4 >> eA[0]) & 1) | (((m4 >> eA[1]) & 1) << 1) | (((m4 >> eA[2]) & 1) << 2) | (((m4 >> eA[3]) & 1) << 3)
                            | (((m4 >> eA[4]) & 1) << 4) | (((m4 >> eA[5]) & 1) << 5) | (((m4 >> eA[6]) & 1) << 6) | (((m4 >> eA[7]) & 1) << 7)
                        )
                        ca = m2_comp[mC][mA]
                        if ca < 0:
                            continue
                        mB = (
                            ((m4 >> eB[0]) & 1) | (((m4 >> eB[1]) & 1) << 1) | (((m4 >> eB[2]) & 1) << 2) | (((m4 >> eB[3]) & 1) << 3)
                            | (((m4 >> eB[4]) & 1) << 4) | (((m4 >> eB[5]) & 1) << 5) | (((m4 >> eB[6]) & 1) << 6) | (((m4 >> eB[7]) & 1) << 7)
                        )
                        cb = m2_comp[mC][mB]
                        if cb < 0:
                            continue
                        sc += tabs[bi][ca][cb]
                    if sc > max_case1_num:
                        max_case1_num = sc

        assert n_case1 == cert["n_case1_reps"]
        lam0_num = max(max_case1_num, max_tail_num)
        lam0 = Fraction(lam0_num, COMMON_DENOM)
        K01_int = max(Q3_ints[0][i][i] for i in range(2))
        K12_int = max(max(Q3_ints[1 + t][i][i] for i in range(8)) for t in (0, 1))
        K02_int = max(Q02_int[i][i] for i in range(nf02))

        summ = cert["summary"]
        assert M_out_num == summ["M_out_num_L3D"]
        assert M_mid_num == summ["M_mid_num_L3D"]
        assert max_case1_num == summ["max_case1_num"]
        assert max_tail_num == summ["max_tail_num"]
        assert lam0.numerator == summ["lambda0_num"] and lam0.denominator == summ["lambda0_den"]
        assert K01_int == summ["K01_int"] and K12_int == summ["K12_int"]
        assert K02_int == summ["K02_int"] and K23_int == summ["K23_int"]

        ms = (time.monotonic_ns() - t0) // 1000000
        print(
            f"  [PASS] {tag}: {nc} Q3 classes, {env02}+{env_q2} envelopes, 15/15 tails, "
            f"{n_case1:,} Case-1 reps -> lambda_0 = {lam0.numerator}/{lam0.denominator} = {frac_to_dec(lam0, 12)} ({ms} ms)"
        )

    tot_ms = (time.monotonic_ns() - t_all) // 1000000
    print(f"\n[PASS] ALL 3 GENERALIZED TURAN CERTIFICATES 100% VERIFIED ZERO-FLOAT in {tot_ms} ms.")


if __name__ == "__main__":
    main()
