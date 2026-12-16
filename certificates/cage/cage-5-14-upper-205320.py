"""Generate the (5, 14)-Cayley graph of order 205320 over PGL(2, 59)."""
import sys
from collections import deque


def encode_sparse6_general(n, edges_by_v):
    """Canonical sparse6 encoder supporting all n >= 2."""
    width = max(1, (n - 1).bit_length())
    output = bytearray(b":")
    if n < 63:
        output.append(63 + n)
    elif n < 258048:
        output.append(126)
        output.extend(63 + ((n >> shift) & 63) for shift in (12, 6, 0))
    else:
        output.extend((126, 126))
        output.extend(63 + ((n >> shift) & 63) for shift in (30, 24, 18, 12, 6, 0))
    buffer = 0
    size = 0

    def write(value):
        nonlocal buffer, size
        buffer = (buffer << (width + 1)) | value
        size += width + 1
        while size >= 6:
            size -= 6
            output.append(63 + (buffer >> size))
            buffer &= (1 << size) - 1

    last = 0
    for v in range(n):
        nbrs_lt = [u for u in edges_by_v[v] if u < v]
        if not nbrs_lt:
            continue
        if v > last + 1:
            write((1 << width) | v)
            last = v
        for u in nbrs_lt:
            write(((v > last) << width) | u)
            last = v
    if size:
        padding = 6 - size
        output.append(63 + (buffer << padding) + (1 << padding) - 1)
    output.append(10)
    return bytes(output)


def main():
    p = 59
    gens_raw = [
        [1, 3, 51, 37],
        [1, 35, 5, 8],
        [1, 47, 54, 43],
        [1, 14, 55, 11],
        [1, 50, 34, 58],
    ]
    inv_p = [0] + [pow(x, p - 2, p) for x in range(1, p)]

    def norm_m(a, b, c, d):
        a %= p
        b %= p
        c %= p
        d %= p
        if a:
            ia = inv_p[a]
            return (1, (b * ia) % p, (c * ia) % p, (d * ia) % p)
        ib = inv_p[b]
        return (0, 1, (c * ib) % p, (d * ib) % p)

    def mul_m(x, y):
        return norm_m(
            x[0] * y[0] + x[1] * y[2],
            x[0] * y[1] + x[1] * y[3],
            x[2] * y[0] + x[3] * y[2],
            x[2] * y[1] + x[3] * y[3],
        )

    gens = [norm_m(*m) for m in gens_raw]
    id_m = (1, 0, 0, 1)
    vid = {id_m: 0}
    verts = [id_m]
    q = deque([0])
    adj = [[]]
    while q:
        ui = q.popleft()
        u = verts[ui]
        for gm in gens:
            v = mul_m(u, gm)
            vi = vid.get(v)
            if vi is None:
                vi = len(verts)
                vid[v] = vi
                verts.append(v)
                adj.append([])
                q.append(vi)
            adj[ui].append(vi)
    adj = [sorted(row) for row in adj]
    assert len(adj) == 205320
    sys.stdout.buffer.write(encode_sparse6_general(len(adj), adj))


if __name__ == "__main__":
    main()
