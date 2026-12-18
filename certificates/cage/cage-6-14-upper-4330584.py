"""Generate the (6, 14)-Cayley graph of order 4330584 over PGL(2, 163)."""
from array import array
import sys


def main():
    p = 163
    gens_raw = [
        (1, 153, 161, 119),
        (1, 22, 37, 100),
        (1, 148, 34, 162),
        (1, 97, 29, 162),
        (1, 45, 141, 162),
        (1, 75, 74, 162),
    ]
    n = p * (p * p - 1)
    assert n == 4330584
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


if __name__ == "__main__":
    main()
