"""Generate the (6, 14)-graph of order 2048256: the Lubotzky-Phillips-Sarnak
Ramanujan graph X^{5,127}, a bipartite Cayley graph of PGL(2, 127).

The six generators are the images mod 127 of the integer quaternions
a + bi + cj + dk of norm 5 with a = 1 and one of b, c, d equal to 2 or -2,
under the map to [[a + bx + dy, c + dx - by], [-c + dx - by, a - bx - dy]]
with (x, y) = (2, 54), a solution of x^2 + y^2 + 1 = 0 mod 127. Each has
determinant 5, a non-square mod 127, so the graph is bipartite.

The graph joins g to g*s for the generators s, so left multiplication by any
element h of the group, g -> h*g, is an automorphism. After the sparse6 line,
one line for each of two such elements, of order 127 and 2, gives the vertex
that each vertex maps to (the automorphism format of the cage checker).
"""
from array import array
import sys


def main():
    p = 127
    x, y = 2, 54
    assert (x * x + y * y + 1) % p == 0
    quaternions = [(1, 2, 0, 0), (1, -2, 0, 0), (1, 0, 2, 0), (1, 0, -2, 0), (1, 0, 0, 2), (1, 0, 0, -2)]
    gens_raw = [
        ((a + b * x + d * y) % p, (c + d * x - b * y) % p, (-c + d * x - b * y) % p, (a - b * x - d * y) % p)
        for a, b, c, d in quaternions
    ]
    n = p * (p * p - 1)
    assert n == 2048256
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
    """The elements of PGL(2, 127) as (a, b, c, d), in the order of their
    vertex numbers: (1, b, c, d) with d != b*c, then (0, 1, c, d) with c != 0."""
    p = 127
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
