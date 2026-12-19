"""Generate a (5, 16)-graph of order 1030200: a bipartite Cayley graph of
PGL(2, 101) from the icosian ring.

The icosians are the maximal order, with 120 units, of the quaternion algebra
(-1, -1) over Q(sqrt 5). The prime 2 is inert in Q(sqrt 5), with residue
field GF(4), so the icosians of norm a power of 2, up to scalars, act on a
5-regular tree, and the units fix a vertex and move its 5 neighbours as A5.
A set of five icosians of norm 2, closed under inverses up to scalars, that
takes that vertex to its five neighbours generates a group acting simply
transitively on the tree, as the Lubotzky-Phillips-Sarnak generators do for
the integer quaternions. The five used here are the icosians of norm 2 that
reduce mod sqrt 5 to one involution of PGL(2, 5) outside PSL(2, 5), written
(a0, a1, a2, a3) for a0 + a1 i + a2 j + a3 k with each coordinate
(m + n sqrt 5) / 4 given as (m, n): an inverse pair and three involutions.

The graph is their Cayley graph mod a prime over 101: sqrt 5 -> 45, and
a0 + a1 i + a2 j + a3 k -> [[a0 + a1 x + a3 y, a2 + a3 x - a1 y],
[-a2 + a3 x - a1 y, a0 - a1 x - a3 y]] with (x, y) = (0, 10), a solution of
x^2 + y^2 + 1 = 0 mod 101. Each matrix has determinant 2, a non-square mod
101, so the graph is bipartite.

The graph joins g to g*s for the generators s, so left multiplication by any
element h of the group, g -> h*g, is an automorphism. After the sparse6 line,
one line for each of two such elements, of order 101 and 2, gives the vertex
that each vertex maps to (the automorphism format of the cage checker).
"""
from array import array
import sys


def main():
    p = 101
    root5 = 45
    x, y = 0, 10
    assert (root5 * root5 - 5) % p == 0 and (x * x + y * y + 1) % p == 0
    icosians = [
        ((0, -2), (-1, 1), (1, 1), (0, 0)),
        ((0, -2), (1, -1), (-1, -1), (0, 0)),
        ((0, 0), (-4, 0), (4, 0), (0, 0)),
        ((0, 0), (-1, -1), (1, -1), (0, -2)),
        ((0, 0), (-1, -1), (1, -1), (0, 2)),
    ]
    quarter = pow(4, p - 2, p)
    gens_raw = []
    for icosian in icosians:
        a0, a1, a2, a3 = [(m + n * root5) * quarter % p for m, n in icosian]
        gens_raw.append(
            ((a0 + a1 * x + a3 * y) % p, (a2 + a3 * x - a1 * y) % p, (-a2 + a3 * x - a1 * y) % p, (a0 - a1 * x - a3 * y) % p)
        )
    n = p * (p * p - 1)
    assert n == 1030200
    p2 = p * p
    p3 = p2 * p
    inv_p = [0] + [pow(x, p - 2, p) for x in range(1, p)]

    # Canonical indexing of PGL(2, p):
    #   (1, b, c, d) with d != b*c mod p  -> code = b*p^2 + c*p + d
    #   (0, 1, c, d) with c != 0          -> code = p^3 + c*p + d
    code_to_id = array("i", [-1]) * (p3 + p2)
    vid = 0
    for b in range(p):
        bp2 = b * p2
        for c in range(p):
            bc = (b * c) % p
            base = bp2 + c * p
            for d in range(p):
                if d != bc:
                    code_to_id[base + d] = vid
                    vid += 1
    for c in range(1, p):
        base = p3 + c * p
        for d in range(p):
            code_to_id[base + d] = vid
            vid += 1
    assert vid == n

    # Streaming canonical sparse6 encoder (long header for n >= 258048).
    width = (n - 1).bit_length()
    step = width + 1
    high_bit = 1 << width
    output = bytearray(b":~~")
    output.extend(63 + ((n >> shift) & 63) for shift in (30, 24, 18, 12, 6, 0))
    buf = 0
    bits = 0
    last = 0

    def write_val(val):
        nonlocal buf, bits
        buf = (buf << step) | val
        bits += step
        while bits >= 6:
            bits -= 6
            output.append(63 + (buf >> bits))
            buf &= (1 << bits) - 1

    # Emit Case 0 vertices: a = 1, (b, c, d) with d != b*c mod p
    v = 0
    for b in range(p):
        for c in range(p):
            bc = (b * c) % p
            for d in range(p):
                if d == bc:
                    continue
                nbrs_lt = []
                for ga, gb, gc, gd in gens_raw:
                    na = (ga + b * gc) % p
                    nb = (gb + b * gd) % p
                    nc = (c * ga + d * gc) % p
                    nd = (c * gb + d * gd) % p
                    if na:
                        ia = inv_p[na]
                        code = ((nb * ia) % p) * p2 + ((nc * ia) % p) * p + ((nd * ia) % p)
                    else:
                        ib = inv_p[nb]
                        code = p3 + ((nc * ib) % p) * p + ((nd * ib) % p)
                    u = code_to_id[code]
                    if u < v:
                        nbrs_lt.append(u)
                if nbrs_lt:
                    nbrs_lt.sort()
                    if v > last + 1:
                        write_val(high_bit | v)
                        last = v
                    for u in nbrs_lt:
                        write_val((high_bit if v > last else 0) | u)
                        last = v
                v += 1

    # Emit Case 1 vertices: a = 0, b = 1, c != 0
    for c in range(1, p):
        for d in range(p):
            nbrs_lt = []
            for ga, gb, gc, gd in gens_raw:
                na = gc
                nb = gd
                nc = (c * ga + d * gc) % p
                nd = (c * gb + d * gd) % p
                if na:
                    ia = inv_p[na]
                    code = ((nb * ia) % p) * p2 + ((nc * ia) % p) * p + ((nd * ia) % p)
                else:
                    ib = inv_p[nb]
                    code = p3 + ((nc * ib) % p) * p + ((nd * ib) % p)
                u = code_to_id[code]
                if u < v:
                    nbrs_lt.append(u)
            if nbrs_lt:
                nbrs_lt.sort()
                if v > last + 1:
                    write_val(high_bit | v)
                    last = v
                for u in nbrs_lt:
                    write_val((high_bit if v > last else 0) | u)
                    last = v
            v += 1

    assert v == n
    if bits:
        pad = 6 - bits
        output.append(63 + (buf << pad) + (1 << pad) - 1)
    output.append(10)
    sys.stdout.buffer.write(output)

    # Automorphisms: left multiplication by h, for h = [[1, 1], [0, 1]] and
    # [[0, 1], [1, 0]], vertex by vertex in the order numbered above
    for ha, hb, hc, hd in [(1, 1, 0, 1), (0, 1, 1, 0)]:
        images = array("i", [0]) * n
        v = 0
        for a, b, c, d in elements():
            na = (ha * a + hb * c) % p
            nb = (ha * b + hb * d) % p
            nc = (hc * a + hd * c) % p
            nd = (hc * b + hd * d) % p
            if na:
                ia = inv_p[na]
                code = ((nb * ia) % p) * p2 + ((nc * ia) % p) * p + ((nd * ia) % p)
            else:
                ib = inv_p[nb]
                code = p3 + ((nc * ib) % p) * p + ((nd * ib) % p)
            images[v] = code_to_id[code]
            v += 1
        sys.stdout.write(" ".join(map(str, images)) + "\n")


def elements():
    """The elements of PGL(2, 101) as (a, b, c, d), in the order of their
    vertex numbers: (1, b, c, d) with d != b*c, then (0, 1, c, d) with c != 0."""
    p = 101
    for b in range(p):
        for c in range(p):
            bc = (b * c) % p
            for d in range(p):
                if d != bc:
                    yield 1, b, c, d
    for c in range(1, p):
        for d in range(p):
            yield 0, 1, c, d


if __name__ == "__main__":
    main()
