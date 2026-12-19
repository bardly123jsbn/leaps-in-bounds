"""H_1(16) (16-regular, girth 12, 2072064 vertices).

Hashimoto 2026 (doi:10.5281/zenodo.24858352). The code is that of the generators
cage-7-11-upper-31456 and cage-10-10-upper-132858 (by ramuza0113-sketch), with
more field orders and the base graphs and splices as functions.

After the sparse6 line, each further line is an automorphism of the graph
(see h1_automorphisms), in the automorphism format of the cage checker.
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


def incidence_graph(order):
    """Point-line incidence graph of H(order): points 0..m-1, then lines."""
    points, lines, pt_lines, _ = build_hexagon(order)
    m = len(points)
    adj = [[] for _ in range(m + len(lines))]
    for x in range(m):
        for l in pt_lines[x]:
            adj[x].append(m + l)
            adj[m + l].append(x)
    return [sorted(r) for r in adj]

def h1_graph(order, lam, hexagon=None):
    """Hashimoto's H_1(q): remove the points and lines of the conic-cone 4-space
    S = {e = 0, f = a} (lines meeting S, points on no other line) and of the
    hyperplane a + c + lam f = 0 (its points, lines inside it)."""
    points, lines, pt_lines, dot = hexagon or build_hexagon(order)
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
    return [sorted(r) for r in adj], sP, sL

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

def h1_automorphisms(order, hexagon, kept_points, kept_lines):
    """Automorphisms of H_1(16), each given as the vertex each vertex maps to,
    for the automorphism format of the cage checker. Each is a collineation
    of H(16) that maps the deleted points and lines (the cone S: e = 0, f = a,
    and the hyperplane a + c + f = 0) onto themselves, so it maps the
    remaining points and lines onto themselves too. In characteristic 2,
    where adding is the same as subtracting, they are the torus element
    (b, c, d) -> (b/t, c, t d), (e, f, g) -> (t e, f, g/t), for t a generator
    of GF(16)*, the root elements b -> b + d, g -> g + e, and a -> a + c,
    b -> b + g, d -> d + e, f -> f + c of G_2(16) (found as the elements of
    root groups of the diagonal torus that keep S and the hyperplane), and
    the Frobenius map, squaring every coordinate. The group they generate
    has order 1920."""
    assert order == 16
    points, lines, _, _ = hexagon
    add, mul, negative, inverse = field_tables(order)
    t, s = 2, inverse[2]
    generators = [
        lambda a, b, c, d, e, f, g: (a, mul[s][b], c, mul[t][d], mul[t][e], f, mul[s][g]),
        lambda a, b, c, d, e, f, g: (a, add[b][d], c, d, e, f, add[e][g]),
        lambda a, b, c, d, e, f, g: (add[a][c], add[b][g], c, add[d][e], e, add[c][f], g),
        lambda *x: tuple(mul[y][y] for y in x),
    ]
    point_id = {p: i for i, p in enumerate(points)}
    line_id = {(line[0], line[1]): i for i, line in enumerate(lines)}
    vertex = {("point", x): i for i, x in enumerate(kept_points)}
    vertex |= {("line", l): len(kept_points) + i for i, l in enumerate(kept_lines)}
    for generator in generators:
        point_image = []
        for point in points:
            mapped = generator(*point)
            scale = mul[inverse[next(x for x in mapped if x)]]
            point_image.append(point_id[tuple(scale[x] for x in mapped)])
        image = [vertex["point", point_image[x]] for x in kept_points]
        for l in kept_lines:
            first, second = sorted(point_image[p] for p in lines[l])[:2]
            image.append(vertex["line", line_id[first, second]])
        yield image


if __name__ == "__main__":
    hexagon = build_hexagon(16)
    adj, kept_points, kept_lines = h1_graph(16, 1, hexagon)
    assert len(adj) == 2072064
    assert all(len(r) == 16 for r in adj)
    sys.stdout.buffer.write(encode_sparse6_general(len(adj), adj))
    for image in h1_automorphisms(16, hexagon, kept_points, kept_lines):
        sys.stdout.write(" ".join(map(str, image)) + "\n")
