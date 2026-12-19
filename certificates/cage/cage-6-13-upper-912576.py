"""Generate a (6, 13)-graph on 912576 vertices: the Cayley graph of SL(2, 97) with three generators and their inverses. After the graph, one automorphism per line, for the cage checker's automorphisms option."""
import sys
from collections import deque


def encode_sparse6(n, adj):
    """sparse6 encoding of a graph on n >= 2 vertices given by sorted adjacency lists."""
    width = max(1, (n - 1).bit_length())
    out = bytearray(b":")
    if n < 63:
        out.append(63 + n)
    elif n < 258048:
        out.append(126)
        out.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        out.extend((126, 126))
        out.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    buf = 0
    size = 0

    def write(value):
        nonlocal buf, size
        buf = (buf << (width + 1)) | value
        size += width + 1
        while size >= 6:
            size -= 6
            out.append(63 + (buf >> size))
            buf &= (1 << size) - 1

    last = 0
    for v in range(n):
        lower = [u for u in adj[v] if u < v]
        if not lower:
            continue
        if v > last + 1:
            write((1 << width) | v)
            last = v
        for u in lower:
            write(((v > last) << width) | u)
            last = v
    if size:
        pad = 6 - size
        out.append(63 + (buf << pad) + (1 << pad) - 1)
    out.append(10)
    return bytes(out)


def main():
    p = 97
    pairs = [[79, 53, 36, 61], [43, 50, 55, 73], [94, 87, 31, 6]]  # one matrix [a, b, c, d] = ((a, b), (c, d)) per inverse pair, det 1 mod p
    kron = 0  # 1: Cayley graph of SL(2, p) x Z_2 with connection set S x {1}
    gens = []
    for a, b, c, d in pairs:
        assert (a * d - b * c) % p == 1
        gens.append((a % p, b % p, c % p, d % p))
        gens.append((d % p, -b % p, -c % p, a % p))

    def mul(x, y):
        return ((x[0] * y[0] + x[1] * y[2]) % p, (x[0] * y[1] + x[1] * y[3]) % p,
                (x[2] * y[0] + x[3] * y[2]) % p, (x[2] * y[1] + x[3] * y[3]) % p)

    start = ((1, 0, 0, 1), 0)
    index = {start: 0}
    verts = [start]
    adj = [[]]
    queue = deque([0])
    while queue:
        i = queue.popleft()
        g, e = verts[i]
        for s in gens:
            w = (mul(g, s), (e + 1) % 2 if kron else 0)
            j = index.get(w)
            if j is None:
                j = len(verts)
                index[w] = j
                verts.append(w)
                adj.append([])
                queue.append(j)
            adj[i].append(j)
    adj = [sorted(row) for row in adj]
    assert len(adj) == 912576
    out = sys.stdout.buffer
    out.write(encode_sparse6(len(adj), adj))
    # Automorphisms, one per line after the graph: left multiplication by each generator (with the parity flip,
    # for the double cover). They generate the whole group, which acts transitively on the vertices.
    del adj
    for s in gens[::2]:
        out.write((" ".join(str(index[(mul(s, g), (e + 1) % 2 if kron else 0)]) for g, e in verts) + "\n").encode())


if __name__ == "__main__":
    main()
