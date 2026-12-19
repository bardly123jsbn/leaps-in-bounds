"""Generate a (6, 15)-graph of order 6825840: a Cayley graph of PSL(2, 239) on
six involutions, the vertices of the icosahedron.

The icosians are the maximal order, with 120 units, of the quaternion algebra
(-1, -1) over Q(sqrt 5). With phi = (1 + sqrt 5) / 2, the six pure icosians
i +- phi j, j +- phi k, k +- phi i (the twelve vertices (0, +-1, +-phi) of the
icosahedron and its cyclic shifts, up to sign) have norm 2 + phi = sqrt 5 * phi,
a generator of the prime over 5, whose residue field is GF(5). The icosians
of norm a power of it, up to scalars, act on a 6-regular tree; the units fix a
vertex and move its 6 neighbours as A5, and these six involutions take it to
its six neighbours, so they generate a group acting simply transitively on
the tree, as the Lubotzky-Phillips-Sarnak generators do for the integer
quaternions. Each is written (a0, a1, a2, a3) for a0 + a1 i + a2 j + a3 k
with each coordinate (m + n sqrt 5) / 4 given as (m, n).

The graph is their Cayley graph mod a prime over 239: sqrt 5 -> 31, and
a0 + a1 i + a2 j + a3 k -> [[a0 + a1 x + a3 y, a2 + a3 x - a1 y],
[-a2 + a3 x - a1 y, a0 - a1 x - a3 y]] with (x, y) = (5, 90), a solution of
x^2 + y^2 + 1 = 0 mod 239. Each matrix has determinant 2 + phi = 18, a
square mod 239, so the graph lies in PSL(2, 239), the matrices of square
determinant up to scalars, and is not bipartite.

The graph joins g to g*s for the generators s, so left multiplication by any
element h of the group, g -> h*g, is an automorphism. After the sparse6 line,
one line for each of two such elements, of order 239 and 2, gives the vertex
that each vertex maps to (the automorphism format of the cage checker).
"""
from array import array
import sys


def main():
    p = 239
    root5 = 31
    x, y = 5, 90
    assert (root5 * root5 - 5) % p == 0 and (x * x + y * y + 1) % p == 0
    icosians = [
        ((0, 0), (4, 0), (2, 2), (0, 0)),
        ((0, 0), (4, 0), (-2, -2), (0, 0)),
        ((0, 0), (0, 0), (4, 0), (2, 2)),
        ((0, 0), (0, 0), (4, 0), (-2, -2)),
        ((0, 0), (2, 2), (0, 0), (4, 0)),
        ((0, 0), (-2, -2), (0, 0), (4, 0)),
    ]
    quarter = pow(4, p - 2, p)
    gens_raw = []
    for icosian in icosians:
        a0, a1, a2, a3 = [(m + n * root5) * quarter % p for m, n in icosian]
        gens_raw.append(
            ((a0 + a1 * x + a3 * y) % p, (a2 + a3 * x - a1 * y) % p, (-a2 + a3 * x - a1 * y) % p, (a0 - a1 * x - a3 * y) % p)
        )
    n = p * (p * p - 1) // 2
    sq = [False] * p
    for t in range(1, p):
        sq[t * t % p] = True
    assert n == 6825840
    p2 = p * p
    p3 = p2 * p
    inv_p = [0] + [pow(x, p - 2, p) for x in range(1, p)]

    # Canonical indexing of PSL(2, p):
    #   (1, b, c, d) with d - b*c a nonzero square mod p  -> code = b*p^2 + c*p + d
    #   (0, 1, c, d) with -c a nonzero square         -> code = p^3 + c*p + d
    code_to_id = array("i", [-1]) * (p3 + p2)
    vid = 0
    for b in range(p):
        bp2 = b * p2
        for c in range(p):
            bc = (b * c) % p
            base = bp2 + c * p
            for d in range(p):
                if sq[(d - bc) % p]:
                    code_to_id[base + d] = vid
                    vid += 1
    for c in range(1, p):
        if not sq[(p - c) % p]:
            continue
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

    # Emit Case 0 vertices: a = 1, (b, c, d) with d - b*c a nonzero square mod p
    v = 0
    for b in range(p):
        for c in range(p):
            bc = (b * c) % p
            for d in range(p):
                if not sq[(d - bc) % p]:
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
        if not sq[(p - c) % p]:
            continue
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
    # [[0, 1], [-1, 0]], vertex by vertex in the order numbered above
    for ha, hb, hc, hd in [(1, 1, 0, 1), (0, 1, p - 1, 0)]:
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
    """The elements of PSL(2, 239) as (a, b, c, d), in the order of their
    vertex numbers: (1, b, c, d) with d - b*c a nonzero square, then (0, 1, c, d) with -c one."""
    p = 239
    sq = [False] * p
    for t in range(1, p):
        sq[t * t % p] = True
    for b in range(p):
        for c in range(p):
            bc = (b * c) % p
            for d in range(p):
                if sq[(d - bc) % p]:
                    yield 1, b, c, d
    for c in range(1, p):
        if not sq[(p - c) % p]:
            continue
        for d in range(p):
            yield 0, 1, c, d


if __name__ == "__main__":
    main()
