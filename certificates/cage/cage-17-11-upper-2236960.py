"""H(16), double-matching (17-regular, girth 11, 2236960 vertices).

Hashimoto 2026 (doi:10.5281/zenodo.24858352). The code is that of the generators
cage-7-11-upper-31456 and cage-10-10-upper-132858 (by ramuza0113-sketch), with
more field orders and the base graphs and splices as functions.

After the sparse6 line, each further line is an automorphism of the graph
(see splice_automorphisms), in the automorphism format of the cage checker.
"""
import itertools
import sys
from collections import deque

def field_tables(order):
    prime, degree, low_terms = {
        5: (5, 1, 0), 7: (7, 1, 0), 8: (2, 3, 3), 9: (3, 2, 1),
        11: (11, 1, 0), 13: (13, 1, 0), 16: (2, 4, 3), 17: (17, 1, 0), 19: (19, 1, 0)
    }[order]
    digits = [[(x // prime**i) % prime for i in range(degree)] for x in range(order)]
    def encode(coefficients):
        return sum((c % prime) * prime**i for i, c in enumerate(coefficients))
    def multiply(left, right):
        coefficients = [0] * (2 * degree - 1)
        for i, x in enumerate(digits[left]):
            for j, y in enumerate(digits[right]):
                coefficients[i+j] += x*y
        for i in range(len(coefficients)-1, degree-1, -1):
            for j, c in enumerate(digits[low_terms]):
                coefficients[i-degree+j] -= coefficients[i]*c
        return encode(coefficients[:degree])
    add = [[encode([u+v for u,v in zip(x,y)]) for y in digits] for x in digits]
    mul = [[multiply(x,y) for y in range(order)] for x in range(order)]
    negative = [row.index(0) for row in add]
    inverse = [0] + [row.index(1) for row in mul[1:]]
    return add, mul, negative, inverse

def build_hexagon(order):
    add, mul, negative, inverse = field_tables(order)
    def normalize(vector):
        scale = mul[inverse[next(x for x in vector if x)]]
        return tuple(scale[x] for x in vector)
    def add_multiple(left, scalar, right):
        scale = mul[scalar]
        return tuple(add[x][scale[y]] for x,y in zip(left,right))
    def dot(u, v):
        s = 0
        for x, y in zip(u, v):
            s = add[s][mul[x][y]]
        return s
    def is_null(point):
        a,b,c,d,e,f,g = point
        return add[add[mul[a][a]][mul[b][e]]][add[mul[c][f]][mul[d][g]]] == 0
    points = [
        (0,)*pv + (1,) + tl
        for pv in range(7)
        for tl in itertools.product(range(order), repeat=6-pv)
        if is_null((0,)*pv + (1,) + tl)
    ]
    point_id = {p: i for i, p in enumerate(points)}
    def directions(point):
        a,b,c,d,e,f,g = point
        A,B,C,D,E,F,G = [negative[x] for x in point]
        rows = [
            [a,0,0,0,b,c,d], [B,a,0,0,0,g,F], [C,0,a,0,G,0,e],
            [D,0,0,a,f,E,0], [e,0,D,c,A,0,0], [f,d,0,B,0,A,0],
            [g,C,b,0,0,0,A], [a,e,f,g,0,0,0],
            [int(j == point.index(1)) for j in range(7)]
        ]
        pivots = []
        for j in range(7):
            h = len(pivots)
            source = next((k for k in range(h,len(rows)) if rows[k][j]), None)
            if source is None: continue
            rows[h], rows[source] = rows[source], rows[h]
            scale = mul[inverse[rows[h][j]]]
            rows[h] = tuple(scale[x] for x in rows[h])
            for k, row in enumerate(rows):
                if k != h and row[j]:
                    rows[k] = add_multiple(row, negative[row[j]], rows[h])
            pivots.append(j)
        basis = []
        for free in range(7):
            if free in pivots: continue
            vector = [0]*7
            vector[free] = 1
            for k, col in enumerate(pivots):
                vector[col] = negative[rows[k][free]]
            basis.append(vector)
        first, second = basis
        yield second
        for t in range(order):
            yield add_multiple(first, t, second)
    lines = []
    for i, point in enumerate(points):
        for direction in directions(point):
            j = point_id[normalize(direction)]
            if j < i: continue
            line = [j]
            for t in range(order):
                j = point_id[normalize(add_multiple(point, t, direction))]
                if j < i: break
                line.append(j)
            else:
                lines.append(tuple(sorted(line)))
    lines.sort()
    pt_lines = [[] for _ in range(len(points))]
    for lid, lpts in enumerate(lines):
        for p in lpts:
            pt_lines[p].append(lid)
    return points, lines, pt_lines, dot

def find_12_cycle(adj):
    dist = [-1] * len(adj)
    parent = [-1] * len(adj)
    dist[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        du = dist[u]
        for v in adj[u]:
            if v == parent[u]: continue
            if dist[v] == -1:
                dist[v] = du + 1
                parent[v] = u
                q.append(v)
            elif du + dist[v] + 1 == 12:
                pu, pv = [], []
                c = u
                while c != -1: pu.append(c); c = parent[c]
                c = v
                while c != -1: pv.append(c); c = parent[c]
                spv = set(pv)
                lca = next(x for x in pu if x in spv)
                if lca == 0:
                    return list(reversed(pu)) + pv[:-1]
    raise RuntimeError("No 12-cycle through 0")

def encode_sparse6_general(n, edges_by_v):
    """Canonical sparse6 encoder supporting all n >= 2 (both < 258048 and >= 258048)."""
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


def incidence_graph(order, hexagon=None):
    """Point-line incidence graph of H(order): points 0..m-1, then lines."""
    points, lines, pt_lines, _ = hexagon or build_hexagon(order)
    m = len(points)
    adj = [[] for _ in range(m + len(lines))]
    for x in range(m):
        for l in pt_lines[x]:
            adj[x].append(m + l)
            adj[m + l].append(x)
    return [sorted(r) for r in adj]

def h1_graph(order, lam):
    """Hashimoto's H_1(q): remove the points and lines of the conic-cone 4-space
    S = {e = 0, f = a} (lines meeting S, points on no other line) and of the
    hyperplane a + c + lam f = 0 (its points, lines inside it)."""
    points, lines, pt_lines, dot = build_hexagon(order)
    S = {i for i, p in enumerate(points) if p[4] == 0 and p[5] == p[0]}
    L1 = {lid for lid, lp in enumerate(lines) if any(p in S for p in lp)}
    P1 = {x for x in range(len(points)) if all(lid in L1 for lid in pt_lines[x])}
    u = (1, 0, 1, 0, 0, lam, 0)
    PH = {i for i, p in enumerate(points) if dot(u, p) == 0}
    LH = {lid for lid, lp in enumerate(lines) if all(p in PH for p in lp)}
    sP = sorted(set(range(len(points))) - (P1 | PH))
    sL = sorted(set(range(len(lines))) - (L1 | LH))
    pm = {x: i for i, x in enumerate(sP)}
    lm = {l: len(sP) + i for i, l in enumerate(sL)}
    adj = [[] for _ in range(len(sP) + len(sL))]
    for x in sP:
        for l in pt_lines[x]:
            if l in lm:
                adj[pm[x]].append(lm[l])
                adj[lm[l]].append(pm[x])
    return [sorted(r) for r in adj]

def _rebuild(adj, removed, pairs):
    keep = [w for w in range(len(adj)) if w not in removed]
    wm = {w: i for i, w in enumerate(keep)}
    adj2 = [set() for _ in range(len(keep))]
    for w in keep:
        for z in adj[w]:
            if z in wm:
                adj2[wm[w]].add(wm[z])
    for a, b in pairs:
        assert b not in adj[a]
        adj2[wm[a]].add(wm[b])
        adj2[wm[b]].add(wm[a])
    return [sorted(s) for s in adj2]

def edge_bijection(adj):
    """Girth 12 to 10, N - 2: remove adjacent v0, u0 and join the other
    neighbours of v0 to those of u0 one to one, closing a 12-cycle into a 10-cycle."""
    cyc = find_12_cycle(adj)
    v0, u0, u1, v1 = cyc[0], cyc[1], cyc[2], cyc[-1]
    A_rest = [x for x in adj[v0] if x not in (u0, v1)]
    B_rest = [y for y in adj[u0] if y not in (v0, u1)]
    return _rebuild(adj, (u0, v0), [(v1, u1)] + list(zip(A_rest, B_rest)))

def vertex_matching(adj):
    """Girth 12 to 11, N - 1, even degree: remove v0 and pair its neighbours,
    pairing its two neighbours on a 12-cycle to leave an 11-cycle."""
    cyc = find_12_cycle(adj)
    v0, u1, u2 = cyc[0], cyc[1], cyc[-1]
    rest = [z for z in adj[v0] if z not in (u1, u2)]
    assert len(rest) % 2 == 0
    pairs = [(u1, u2)] + [(rest[2*i], rest[2*i+1]) for i in range(len(rest) // 2)]
    return _rebuild(adj, (v0,), pairs)

def double_matching(adj):
    """Girth 12 to 11, N - 2, odd degree: remove adjacent v0, u0 (u0 off a
    12-cycle through v0) and pair the other neighbours of each."""
    cyc = find_12_cycle(adj)
    v0, u1, u2 = cyc[0], cyc[1], cyc[-1]
    others = [z for z in adj[v0] if z not in (u1, u2)]
    u0 = others[0]
    A_rest = others[1:]
    B_all = [z for z in adj[u0] if z != v0]
    assert len(A_rest) % 2 == 0 and len(B_all) % 2 == 0
    pairs = ([(u1, u2)] + [(A_rest[2*i], A_rest[2*i+1]) for i in range(len(A_rest) // 2)]
             + [(B_all[2*i], B_all[2*i+1]) for i in range(len(B_all) // 2)])
    return _rebuild(adj, (u0, v0), pairs)

def splice_automorphisms(order, hexagon, matrices, removed):
    """Automorphisms of a splice of the incidence graph of H(order), each
    given as the vertex each vertex maps to, for the automorphism format of
    the cage checker. Each matrix acts on the points of the quadric, and so
    on the incidence graph (points 0 to m - 1, then the lines), and must fix
    every neighbour of the removed point and line. The splice only removes
    those two and joins some of their neighbours, so the matrix then maps
    the spliced graph onto itself, with the remaining vertices renumbered in
    order as in _rebuild."""
    import numpy as np
    points, lines, _, _ = hexagon
    add, mul, _, inverse = (np.array(table) for table in field_tables(order))
    P = np.array(points)
    L = np.array(lines)
    m = len(P)
    weights = order ** np.arange(6, -1, -1)
    codes = P @ weights
    by_code = np.argsort(codes)
    line_keys = L[:, 0] * m + L[:, 1]
    by_key = np.argsort(line_keys)
    keep = np.setdiff1d(np.arange(m + len(L)), removed)
    new_id = np.full(m + len(L), -1)
    new_id[keep] = np.arange(len(keep))
    for matrix in matrices:
        image = np.zeros_like(P)
        for i in range(7):
            for j in range(7):
                image[:, i] = add[image[:, i], mul[matrix[i][j], P[:, j]]]
        pivots = image[np.arange(m), (image != 0).argmax(axis=1)]
        image = mul[inverse[pivots][:, None], image]
        found = np.searchsorted(codes, image @ weights, sorter=by_code)
        point_image = by_code[np.minimum(found, m - 1)]
        assert (codes[point_image] == image @ weights).all()
        ends = np.sort(point_image[L], axis=1)
        keys = ends[:, 0] * m + ends[:, 1]
        found = np.searchsorted(line_keys, keys, sorter=by_key)
        line_image = by_key[np.minimum(found, len(L) - 1)]
        assert (line_keys[line_image] == keys).all()
        base = np.concatenate([point_image, m + line_image])
        assert (base[removed] == removed).all()
        yield new_id[base[keep]].tolist()


# Elements of G_2(16), as matrices acting on the points (a, b, c, d, e, f, g)
# of the quadric, in the field numbering of field_tables, that fix every line
# through the removed point and every point on the removed line. They are
# the root elements x_r(1) and x_r(t) of G_2(16), for the four positive roots
# r = a + b, 2a + b, 3a + b and 3a + 2b that are not simple, conjugated from
# the flag fixed by the upper triangular Borel subgroup to the removed flag
# (see notes/cage.md). The checker checks that they are automorphisms, so how
# they were found needn't be trusted.
AUTOMORPHISMS = [
    [[1, 0, 0, 0, 1, 1, 0], [0, 0, 1, 0, 1, 1, 0], [0, 1, 0, 0, 1, 1, 0], [0, 1, 1, 1, 0, 0, 0], [0, 1, 1, 1, 0, 1, 1], [0, 1, 1, 1, 1, 0, 1], [0, 1, 1, 0, 0, 0, 1]],
    [[1, 0, 0, 0, 2, 2, 0], [0, 5, 4, 0, 4, 4, 0], [0, 4, 5, 0, 4, 4, 0], [0, 2, 2, 1, 0, 0, 0], [0, 4, 4, 2, 5, 4, 2], [0, 4, 4, 2, 4, 5, 2], [0, 2, 2, 0, 0, 0, 1]],
    [[1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]],
    [[1, 0, 0, 6, 0, 0, 6], [0, 3, 0, 0, 0, 2, 0], [0, 0, 3, 0, 2, 0, 0], [0, 0, 0, 5, 0, 0, 4], [0, 0, 2, 0, 3, 0, 0], [0, 2, 0, 0, 0, 3, 0], [0, 0, 0, 4, 0, 0, 5]],
    [[1, 1, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 1], [0, 1, 0, 1, 0, 1, 0], [0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 1, 1]],
    [[1, 2, 0, 0, 0, 2, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 2, 0, 0, 2], [0, 2, 0, 1, 0, 2, 0], [0, 0, 0, 2, 1, 0, 2], [0, 0, 0, 0, 0, 1, 0], [0, 2, 0, 0, 0, 2, 1]],
    [[1, 1, 1, 0, 1, 1, 0], [0, 1, 0, 1, 0, 0, 1], [0, 0, 1, 1, 0, 0, 1], [0, 1, 1, 1, 1, 1, 0], [0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 1, 0, 1, 1], [0, 1, 1, 0, 1, 1, 1]],
    [[1, 2, 2, 0, 2, 2, 0], [0, 1, 0, 2, 0, 0, 2], [0, 0, 1, 2, 0, 0, 2], [0, 2, 2, 1, 2, 2, 0], [0, 0, 0, 2, 1, 0, 2], [0, 0, 0, 2, 0, 1, 2], [0, 2, 2, 0, 2, 2, 1]],
]

if __name__ == "__main__":
    hexagon = build_hexagon(16)
    base = incidence_graph(16, hexagon)
    adj = double_matching(base)
    assert len(adj) == 2236960
    assert all(len(r) == 17 for r in adj)
    sys.stdout.buffer.write(encode_sparse6_general(len(adj), adj))
    # The point and line that double_matching removes
    cycle = find_12_cycle(base)
    others = [z for z in base[cycle[0]] if z not in (cycle[1], cycle[-1])]
    removed = [cycle[0], others[0]]
    assert removed == [0, 1118483]
    for image in splice_automorphisms(16, hexagon, AUTOMORPHISMS, removed):
        sys.stdout.write(" ".join(map(str, image)) + "\n")
