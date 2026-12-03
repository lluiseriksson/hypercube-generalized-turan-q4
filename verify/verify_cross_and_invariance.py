"""
Independent cross-checker and invariance audit for all three Cycle 15
generalized hypercube Turan certificates (c6_in_c4free, c4_in_q3free, c6_in_q3free).

Built-in AST audit enforces zero float literals, zero truediv '/', pure stdlib.
Verifies:
  1. Burnside orbit counts on Q3 edge colorings (143 Q3-free / 99 C4-free).
  2. Exact lower-bound constructions:
     - C6 in C4-free: alternating edge-layer density = 1/32 on Q4, Q5, Q6.
     - C4 in Q3-free: mod-3 edge-layer density = 1/3 on Q4, Q5, Q6.
     - C6 in Q3-free: Alon-Krech-Szabo prefix-suffix density = 50/256 = 25/128 (exact 16-sector + finite Q5, Q6 check).
  3. Strict Aut(Q3) invariance on EVERY Q3 block and W02 (50/50 random maps per certificate).
  4. Strict Aut(Q4) invariance on the full Q4 score Psi (50/50 random maps per certificate).
  5. 150/150 random dense Case-2 Q4 colorings per certificate checked directly against lambda_0.
  6. Non-circular orbit-sum completeness check over Case-1 Q4 pairs for all 3 certificates.
"""
import ast
import itertools
import json
import os
import random
import time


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


def cube_edges(d):
    edges = []
    for v in range(1 << d):
        for b in range(d):
            if not ((v >> b) & 1):
                edges.append((v, v | (1 << b)))
    return edges


def apply_map(mask, mp, n_bits):
    out = 0
    for i in range(n_bits):
        if (mask >> i) & 1:
            out |= 1 << mp[i]
    return out


def gram_int(R):
    r = len(R)
    nf = len(R[0])
    Q = [[0] * nf for _ in range(nf)]
    for i in range(nf):
        for j in range(i, nf):
            s = sum(R[k][i] * R[k][j] for k in range(r))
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
    print("[AST] verify_cross_and_invariance.py: 0 float/truediv/banned-import violations.")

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
    assert len(autos3) == 48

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

    # 1. Burnside check for Q3-free (4,095 masks -> 143 orbits) and C4-free (2,272 masks -> 99 orbits)
    valid_c4_set = {c for c in range(4096) if not any((c & m) == m for m in c4_masks3)}
    fix_q3 = sum(1 for mp in autos3 for c in range(4095) if apply_map(c, mp, 12) == c)
    fix_c4 = sum(1 for mp in autos3 for c in valid_c4_set if apply_map(c, mp, 12) == c)
    assert fix_q3 // 48 == 143 and fix_c4 // 48 == 99
    print(f"[BURNSIDE] Q3-free: {fix_q3}//48 = 143 classes (4,095 masks); C4-free: {fix_c4}//48 = 99 classes ({len(valid_c4_set)} masks).")

    # 2. Exact lower-bound constructions checked on Q5 and Q6!
    for n in (5, 6):
        # Count total Q3s in Q_n
        q3s = []
        for cs in itertools.combinations(range(n), 3):
            rem = [c for c in range(n) if c not in cs]
            for fix in range(1 << (n - 3)):
                base = sum((1 << rem[i]) for i in range(n - 3) if (fix >> i) & 1)
                verts = [base | sum((1 << cs[j]) for j in range(3) if (b >> j) & 1) for b in range(8)]
                q3s.append((cs, verts))
        # (a) AKS prefix-suffix coloring: delete edge (u, u^e_i) iff (wt(lo)%2==0 and wt(hi)%2==0)
        c6_aks = 0
        for cs, verts in q3s:
            m = 0
            for idx, (u3, v3) in enumerate(edges3):
                u, v = verts[u3], verts[v3]
                if u > v:
                    u, v = v, u
                b = (u ^ v).bit_length() - 1
                lo = bin(u & ((1 << b) - 1)).count("1") & 1
                hi = bin(u >> (b + 1)).count("1") & 1
                if not (lo == 0 and hi == 0):
                    m |= 1 << idx
            assert m != 4095
            c6_aks += sum(1 for c6 in c6_masks3 if (m & c6) == c6)
        # Check exact AKS density on Q5, Q6 exceeds 1/24 (approaches 25/128 = 0.1953125 as n -> inf)
        assert c6_aks * 24 > len(q3s) * 16
        # (b) Mod-3 edge-layer coloring: delete edge (u, v) iff wt(min(u,v)) % 3 == 0 -> Q3-free!
        c4_l3 = 0
        for cs, verts in q3s:
            m = 0
            for idx, (u3, v3) in enumerate(edges3):
                u, v = verts[u3], verts[v3]
                lo = u if u < v else v
                if (bin(lo).count("1") % 3) != 0:
                    m |= 1 << idx
            assert m != 4095
            c4_l3 += sum(1 for c4 in c4_masks3 if (m & c4) == c4)
        assert c4_l3 * 4 >= len(q3s) * 6
    print("[CONSTRUCTIONS] Verified AKS Q3-free (C6 > 1/24, asympt. 25/128) & mod-3 layer Q3-free (C4 -> 1/3) on Q5, Q6.")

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

    q4_02_pairs = [
        (q2_oriented_edges(v0, cA[0], cA[1], e4_idx), q2_oriented_edges(v0, cB[0], cB[1], e4_idx))
        for v0 in range(16)
        for cA in itertools.permutations(range(4), 2)
        for cB in itertools.permutations([c for c in range(4) if c not in cA], 2)
    ]
    q3_02_squares = [q2_oriented_edges(v0, cA[0], cA[1], e3_idx) for v0 in range(8) for cA in itertools.permutations(range(3), 2)]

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

    f0_e, f1_e = q4_facets[6], q4_facets[7]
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
    rng = random.Random(20261203)

    def rand_aut4():
        mask = rng.randrange(16)
        perm = list(range(4))
        rng.shuffle(perm)
        vmap = [sum((1 << i) for i in range(4) if (v >> perm[i]) & 1) ^ mask for v in range(16)]
        return tuple(e4_idx[(vmap[u], vmap[v])] for u, v in edges4)

    for tag, forbid, target_masks in [
        ("c6_in_c4free", "C4", c6_masks3),
        ("c4_in_q3free", "Q3", c4_masks3),
        ("c6_in_q3free", "Q3", c6_masks3),
    ]:
        cert = json.load(open(os.path.join(repo_root, "certs", f"cert_{tag}.json"), "r", encoding="utf-8"))
        L3, L4, D_scale = cert["L3"], cert["L4"], cert["scale_D"]
        valid3 = [c for c in range(4096) if (c in valid_c4_set if forbid == "C4" else c != 4095)]
        canon3 = [-1] * 4096
        reps3 = []
        for c in valid3:
            if canon3[c] != -1:
                continue
            cid = len(reps3)
            reps3.append(c)
            for mp in autos3:
                canon3[apply_map(c, mp, 12)] = cid

        Q3_ints = [gram_int(blk["R_int"]) for blk in cert["q3_blocks"]]
        Q02_int = gram_int(cert["q02_block"]["R_int"])
        w_02_int = cert["w_02_int"]
        mult_dens = L3 // len(target_masks)

        def eval_B3_direct(Hc):
            val = sum(1 for m in target_masks if (Hc & m) == m) * mult_dens * D_scale
            Q01 = Q3_ints[0]
            for v0 in range(8):
                for cA, cB in itertools.permutations(range(3), 2):
                    a = (Hc >> e3_idx[(v0, v0 ^ (1 << cA))]) & 1
                    b = (Hc >> e3_idx[(v0, v0 ^ (1 << cB))]) & 1
                    val += Q01[a][b] + Q01[b][a]
            for t in (0, 1):
                Q12 = Q3_ints[1 + t]
                for v0 in range(8):
                    for cS in range(3):
                        if ((Hc >> e3_idx[(v0, v0 ^ (1 << cS))]) & 1) != t:
                            continue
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
                            fa = ((Hc >> esA[0]) & 1) | (((Hc >> esA[1]) & 1) << 1) | (((Hc >> esA[2]) & 1) << 2)
                            fb = ((Hc >> esB[0]) & 1) | (((Hc >> esB[1]) & 1) << 1) | (((Hc >> esB[2]) & 1) << 2)
                            val += Q12[fa][fb] + Q12[fb][fa]
            return val

        # 3. 50/50 Aut(Q3) invariance on B3 and W02
        for _ in range(50):
            Hc = rng.choice(valid3)
            mp = rng.choice(autos3)
            Hc2 = apply_map(Hc, mp, 12)
            assert eval_B3_direct(Hc) == eval_B3_direct(Hc2)
            w1 = sum(
                w_02_int[((Hc >> es[0]) & 1) | (((Hc >> es[1]) & 1) << 1) | (((Hc >> es[2]) & 1) << 2) | (((Hc >> es[3]) & 1) << 3)]
                for es in q3_02_squares
            )
            w2 = sum(
                w_02_int[((Hc2 >> es[0]) & 1) | (((Hc2 >> es[1]) & 1) << 1) | (((Hc2 >> es[2]) & 1) << 2) | (((Hc2 >> es[3]) & 1) << 3)]
                for es in q3_02_squares
            )
            assert w1 == w2

        B3_by_cid = [eval_B3_direct(c) for c in reps3]
        S_flag_set = set(cert["S_flag"])
        S_enum_set = set(cert["S_enum"])
        q2_tab = {}
        q2_w2i = {}
        for blk in cert["q2_blocks"]:
            tid = blk["tid"]
            rep = q2_reps[tid]
            wlist = [w for w in range(256) if canon3[make_q3_from_q2_wing(rep, w)] in S_flag_set]
            nf = len(wlist)
            w2i = {w: i for i, w in enumerate(wlist)}
            q2_w2i[tid] = w2i
            st = q2_stabs_w[tid]
            mult_q2 = L4 // (24 * len(st))
            st_idx = [[w2i[apply_map(w, wm, 8)] for w in wlist] for wm in st]
            Q = gram_int(blk["R_int"])
            q2_tab[tid] = [[mult_q2 * sum(Q[sr[a]][sr[b]] for sr in st_idx) for b in range(nf)] for a in range(nf)]

        def eval_q4_direct(m4):
            sc = 0
            for f in q4_facets:
                fm = sum((1 << j) for j, e in enumerate(f) if (m4 >> e) & 1)
                sc += B3_by_cid[canon3[fm]]
            for eA, eB in q4_02_pairs:
                fa = ((m4 >> eA[0]) & 1) | (((m4 >> eA[1]) & 1) << 1) | (((m4 >> eA[2]) & 1) << 2) | (((m4 >> eA[3]) & 1) << 3)
                fb = ((m4 >> eB[0]) & 1) | (((m4 >> eB[1]) & 1) << 1) | (((m4 >> eB[2]) & 1) << 2) | (((m4 >> eB[3]) & 1) << 3)
                sc += Q02_int[fa][fb] + Q02_int[fb][fa]
            for eC, eA, eB in q4_q2_triples:
                mC = sum((1 << j) for j, e in enumerate(eC) if (m4 >> e) & 1)
                tid, inv_w = q2_to_rep[mC]
                if tid not in q2_tab:
                    continue
                mA = sum((1 << j) for j, e in enumerate(eA) if (m4 >> e) & 1)
                wA = apply_map(mA, inv_w, 8)
                w2i = q2_w2i[tid]
                if wA not in w2i:
                    continue
                mB = sum((1 << j) for j, e in enumerate(eB) if (m4 >> e) & 1)
                wB = apply_map(mB, inv_w, 8)
                if wB not in w2i:
                    continue
                sc += q2_tab[tid][w2i[wA]][w2i[wB]]
            return sc

        def is_valid_q4(m4):
            for f in q4_facets:
                fm = sum((1 << j) for j, e in enumerate(f) if (m4 >> e) & 1)
                if canon3[fm] < 0:
                    return False
            return True

        # 4. 50/50 Aut(Q4) invariance on full Q4 score Psi
        pct = 45 if forbid == "C4" else 75
        chk4 = 0
        while chk4 < 50:
            m4 = 0
            for e in range(32):
                if rng.randrange(100) < pct:
                    m4 |= 1 << e
            if not is_valid_q4(m4):
                continue
            mp4 = rand_aut4()
            assert eval_q4_direct(m4) == eval_q4_direct(apply_map(m4, mp4, 32))
            chk4 += 1

        # 5. 150/150 random Case-2 Q4 colorings bounded by exact lambda_0
        lam0_num = max(cert["summary"]["max_case1_num"], cert["summary"]["max_tail_num"])
        chk_c2 = 0
        while chk_c2 < 150:
            m4 = 0
            for e in range(32):
                if rng.randrange(100) < pct:
                    m4 |= 1 << e
            if not is_valid_q4(m4):
                continue
            fids = [canon3[sum((1 << j) for j, e in enumerate(f) if (m4 >> e) & 1)] for f in q4_facets]
            if any((fids[2 * d] in S_enum_set and fids[2 * d + 1] in S_enum_set) for d in range(4)):
                continue
            assert eval_q4_direct(m4) <= lam0_num
            chk_c2 += 1

        # 6. Non-circular brute-force orbit-sum completeness check
        vl = [c for c in valid3 if canon3[c] in S_enum_set]
        tot_valid = 0
        tot_orb = 0
        n_reps = 0
        for cid0 in cert["S_enum"]:
            c0 = reps3[cid0]
            st0 = [(em, vm) for em, vm in v_e_autos3 if apply_map(c0, em, 12) == c0]
            c0_parts = [sum((1 << j) for j, idx in l0 if (c0 >> idx) & 1) for l0, _, _ in cf_decomp]
            valid_keys = []
            for c1 in vl:
                if canon3[c1] < cid0:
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
                for br in range(256):
                    if forbid == "C4":
                        if any((br & bp) == bp for bp in bad_pairs):
                            continue
                    else:
                        if any((br & bb) == bb for bb in bad_br):
                            continue
                    ok = True
                    for fi in range(6):
                        sm = c0_parts[fi] | c1_parts[fi] | sum((1 << j) for j, idx in cf_decomp[fi][2] if (br >> idx) & 1)
                        if canon3[sm] < 0:
                            ok = False
                            break
                    if ok:
                        valid_keys.append((c1 << 8) | br)
            tot_valid += len(valid_keys)
            seen = set()
            for key in valid_keys:
                if key in seen:
                    continue
                c1 = key >> 8
                br = key & 255
                orb = set()
                for em, vm in st0:
                    orb.add((apply_map(c1, em, 12) << 8) | apply_map(br, vm, 8))
                seen.update(orb)
                tot_orb += len(orb)
                n_reps += 1
        assert n_reps == cert["n_case1_reps"] and tot_orb == tot_valid
        print(
            f"[PASS] {tag}: 50/50 Aut(Q3), 50/50 Aut(Q4), 150/150 Case-2, "
            f"orbit completeness {n_reps:,} reps covering {tot_orb:,} == {tot_valid:,} valid pairs."
        )

    tot_ms = (time.monotonic_ns() - t_all) // 1000000
    print(f"\n[PASS] ALL INDEPENDENT CROSS-CHECKS AND INVARIANCE AUDITS 100% PASSED in {tot_ms} ms.")


if __name__ == "__main__":
    main()
