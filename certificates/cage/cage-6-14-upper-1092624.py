"""Generate a (6, 14)-graph of order 1092624: a bipartite Cayley graph of
PGL(2, 103) on six Hurwitz quaternions of norm 5.

The Hurwitz quaternions are the maximal order of the rational quaternion
algebra with i^2 = j^2 = -1, with 24 units. Those of norm a power of 5, up to
scalars, act on the 6-regular tree of PGL(2, Q_5), and a set of six of norm
5 that is closed under conjugation up to sign and takes the vertex fixed by
the units to its six neighbours generates a group acting simply transitively
on the tree. The Lubotzky-Phillips-Sarnak generators 1 +- 2i, 1 +- 2j,
1 +- 2k are one such set; up to conjugation by the units there are 152. The
one used here is

    (3 +- 3i +- (j + k)) / 2  (four elements, two conjugate pairs),
    2j + k,  j + 2k           (two involutions).

The graph is their Cayley graph mod 103, under i -> [[0, -1], [1, 0]],
j -> [[u, v], [v, -u]] with (u, v) = (2, 43), u^2 + v^2 = -1 mod 103. Each
matrix has determinant 5, a non-square mod 103, so the graph is bipartite.

The graph joins g to g*s for the generators s, so left multiplication by any
element h of the group, g -> h*g, is an automorphism. After the sparse6 line,
one line for each of two such elements, of order 103 and 2, gives the vertex
that each vertex maps to (the automorphism format of the cage checker).
"""
from array import array
import sys


def main():
    p = 103
    a, u, v = -1, 2, 43
    assert (u * u - a * v * v - (-1)) % p == 0
    # twice the coordinates (c0, c1, c2, c3) of c0 + c1 i + c2 j + c3 k
    doubled = [(3, 3, 1, 1), (3, 3, -1, -1), (3, -3, 1, 1), (3, -3, -1, -1), (0, 0, 4, 2), (0, 0, 2, 4)]
    half = (p + 1) // 2
    gens_raw = []
    for quaternion in doubled:
        c0, c1, c2, c3 = [c * half % p for c in quaternion]
        # i -> [[0, a], [1, 0]], j -> [[u, -a v], [v, -u]], k = i j -> [[a v, -a u], [u, -a v]]
        gens_raw.append(
            (
                (c0 + c2 * u + c3 * a * v) % p,
                (c1 * a - c2 * a * v - c3 * a * u) % p,
                (c1 + c2 * v + c3 * u) % p,
                (c0 - c2 * u - c3 * a * v) % p,
            )
        )
    n = p * (p * p - 1)
    assert n == 1092624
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
    """The elements of PGL(2, 103) as (a, b, c, d), in the order of their
    vertex numbers: (1, b, c, d) with d != b*c, then (0, 1, c, d) with c != 0."""
    p = 103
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
