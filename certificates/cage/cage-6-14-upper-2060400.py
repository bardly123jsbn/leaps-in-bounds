#!/usr/bin/env python3
"""Generator for 6-regular graph of exact girth 14 on 2060400 vertices.
Construction: SymDoubleCover(SL2xZm)xK2 (q=101, m=1). Lazebnik-Ustimenko-Woldar 1997"""
import sys

Q = 101
M = 1
IS_SEMI = False
IS_BIP = True
IS_UNSYM_BICAY = False
GENS = [(76, 52, 98, 87, 0), (87, 49, 3, 76, 0), (54, 0, 87, 58, 0), (58, 0, 14, 54, 0), (19, 87, 52, 84, 0), (84, 14, 49, 19, 0)]

def step(u, g):
    ua, ub, uc, ud, uz, uside = u
    ga, gb, gc, gd, gz = g
    q = Q
    if IS_SEMI and uz == 1:
        gb = (-gb) % q
        gc = (-gc) % q
    ra = (ua * ga + ub * gc) % q
    rb = (ua * gb + ub * gd) % q
    rc = (uc * ga + ud * gc) % q
    rd = (uc * gb + ud * gd) % q
    rz = (uz ^ gz) if IS_SEMI else ((uz + gz) % M)
    rside = (uside ^ 1) if IS_BIP else 0
    return (ra, rb, rc, rd, rz, rside)

def inv_gen(g):
    a, b, c, d, z = g
    return (d % Q, (-b) % Q, (-c) % Q, a % Q, (-z) % M)

def left(h, u):
    """The vertex h*u, for a group element h = (a, b, c, d, z) under the same
    product as step. Left multiplication by h is an automorphism: it maps the
    edge u ~ u*g to h*u ~ h*u*g. In a bipartite double cover (IS_BIP without
    IS_UNSYM_BICAY) it also changes side, as h is one step from the identity;
    in a bi-Cayley graph it keeps the side."""
    ha, hb, hc, hd, hz = h
    ua, ub, uc, ud, uz, uside = u
    q = Q
    if IS_SEMI and hz == 1:
        ub = (-ub) % q
        uc = (-uc) % q
    ra = (ha * ua + hb * uc) % q
    rb = (ha * ub + hb * ud) % q
    rc = (hc * ua + hd * uc) % q
    rd = (hc * ub + hd * ud) % q
    rz = (hz ^ uz) if IS_SEMI else ((hz + uz) % M)
    rside = (uside ^ 1) if (IS_BIP and not IS_UNSYM_BICAY) else uside
    return (ra, rb, rc, rd, rz, rside)

def encode_sparse6(n, adj):
    out = bytearray(b':')
    if n <= 62:
        out.append(n + 63)
    elif n <= 258047:
        out.append(126)
        out.append(((n >> 12) & 63) + 63)
        out.append(((n >> 6) & 63) + 63)
        out.append((n & 63) + 63)
    else:
        out.append(126)
        out.append(126)
        for sh in (30, 24, 18, 12, 6, 0):
            out.append(((n >> sh) & 63) + 63)
    k_bits = (n - 1).bit_length()
    buf = 0
    cnt = 0
    cur_v = 0
    for v in range(n):
        lows = sorted(u for u in adj[v] if u < v)
        for u in lows:
            if v == cur_v:
                bits = (0, 1), (u, k_bits)
            elif v == cur_v + 1:
                cur_v = v
                bits = (1, 1), (u, k_bits)
            else:
                cur_v = v
                bits = (1, 1), (v, k_bits), (0, 1), (u, k_bits)
            for val, nb in bits:
                buf = (buf << nb) | val
                cnt += nb
                while cnt >= 6:
                    cnt -= 6
                    out.append(((buf >> cnt) & 63) + 63)
                buf &= (1 << cnt) - 1
    if cnt > 0:
        pad = 6 - cnt
        out.append((((buf << pad) | ((1 << pad) - 1)) & 63) + 63)
    out.append(10)
    return bytes(out)

def main():
    inv_gens = [inv_gen(g) for g in GENS]
    start = (1, 0, 0, 1, 0, 0)
    seen = {start}
    queue = [start]
    idx = 0
    while idx < len(queue):
        u = queue[idx]
        idx += 1
        active = inv_gens if (IS_UNSYM_BICAY and u[5] == 1) else GENS
        for g in active:
            v = step(u, g)
            if v not in seen:
                seen.add(v)
                queue.append(v)
    verts = sorted(queue)
    id_map = {v: i for i, v in enumerate(verts)}
    adj = []
    for u in verts:
        active = inv_gens if (IS_UNSYM_BICAY and u[5] == 1) else GENS
        adj.append([id_map[step(u, g)] for g in active])
    sys.stdout.buffer.write(encode_sparse6(len(verts), adj))
    # Automorphisms (the cage checker's format): after the sparse6 line, one
    # line per generator h other than the identity, giving the image of each
    # vertex under left multiplication by h
    for h in GENS:
        if h == (1, 0, 0, 1, 0):
            continue
        images = [id_map[left(h, u)] for u in verts]
        sys.stdout.buffer.write((" ".join(map(str, images)) + "\n").encode())

if __name__ == '__main__':
    main()
