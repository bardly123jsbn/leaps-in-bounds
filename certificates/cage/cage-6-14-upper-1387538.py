"""Generate a (6, 14)-graph on 1387538 vertices: the bipartite double cover of a Cayley graph of the Frobenius group Z_6869 x| Z_101. After the graph, one automorphism per line, for the cage checker's automorphisms option."""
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
    N, M, r = 6869, 101, 3877  # the group Z_N x| Z_M: (x, y)(u, v) = (x + u mod M, y r^u + v mod N)
    gens = [[68, 4741], [7, 6818], [17, 1054]]  # one element [x, y] per inverse pair
    kron = 1  # 1: Cayley graph of the group x Z_2 with connection set S x {1} (bipartite double cover)
    assert pow(r, M, N) == 1
    rp = [pow(r, u, N) for u in range(M)]

    def mul(a, b):
        return ((a[0] + b[0]) % M, (a[1] * rp[b[0]] + b[1]) % N)

    def inv(a):
        x = -a[0] % M
        return (x, (-a[1] * rp[x]) % N)

    conn = []
    for g in gens:
        conn += [tuple(g), inv(tuple(g))]
    start = (0, 0, 0)
    index = {start: 0}
    verts = [start]
    adj = [[]]
    queue = deque([0])
    while queue:
        i = queue.popleft()
        g = verts[i]
        for s in conn:
            w = mul(g[:2], s) + ((g[2] + 1) % 2 if kron else 0,)
            j = index.get(w)
            if j is None:
                j = len(verts)
                index[w] = j
                verts.append(w)
                adj.append([])
                queue.append(j)
            adj[i].append(j)
    adj = [sorted(row) for row in adj]
    assert len(adj) == 1387538
    out = sys.stdout.buffer
    out.write(encode_sparse6(len(adj), adj))
    # Automorphisms, one per line after the graph: left multiplication by each generator, with the parity flip
    # for the double cover. They generate the group x Z_2, which acts transitively on the vertices.
    del adj
    for s in conn[::2]:
        out.write((" ".join(str(index[mul(s, v[:2]) + ((v[2] + 1) % 2 if kron else 0,)]) for v in verts) + "\n").encode())


if __name__ == "__main__":
    main()
