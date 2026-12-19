"""Graphs: witness formats, and the properties families check."""

from typing import Any, Iterator, Mapping

import numpy as np

from .errors import CertificateError
from .witness import read_witness_data


def decode_values(data: str, header: str) -> list[int]:
    """Convert graph6/sparse6 characters to 6-bit values, dropping the
    optional header."""
    data = data.strip()
    if data.startswith(header):
        data = data[len(header):]
    values = [ord(c) - 63 for c in data]
    if not values or any(v < 0 or v > 63 for v in values):
        raise CertificateError(f"Invalid {header.strip('<>')} data")
    return values


def decode_size(values: list[int]) -> tuple[int, list[int]]:
    """Read the number of vertices from the start of graph6/sparse6 values,
    returning it and the remaining values."""
    if values[0] < 63:
        return values[0], values[1:]
    if values[1] < 63:
        return (values[1] << 12) | (values[2] << 6) | values[3], values[4:]
    n = 0
    for v in values[2:8]:
        n = (n << 6) | v
    return n, values[8:]


def encode_size(n: int) -> list[int]:
    if n < 63:
        return [n]
    if n < 258048:
        return [63, (n >> 12) & 63, (n >> 6) & 63, n & 63]
    return [63, 63] + [(n >> (6 * k)) & 63 for k in range(5, -1, -1)]


def decode_graph6(data: str) -> list[int]:
    """Decode a graph6 string into a list of adjacency bitsets."""
    n, values = decode_size(decode_values(data, ">>graph6<<"))
    num_bits = n * (n - 1) // 2
    if len(values) != (num_bits + 5) // 6:
        raise CertificateError(f"graph6 data has wrong length for {n} vertices")
    bits = [(v >> (5 - k)) & 1 for v in values for k in range(6)]
    adj = [0] * n
    index = 0
    for j in range(1, n):
        for i in range(j):
            if bits[index]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            index += 1
    return adj


def encode_graph6(adj: list[int]) -> str:
    """Encode a list of adjacency bitsets as a graph6 string."""
    n = len(adj)
    values = encode_size(n)
    bits = [(adj[i] >> j) & 1 for j in range(1, n) for i in range(j)]
    bits += [0] * (-len(bits) % 6)
    for k in range(0, len(bits), 6):
        values.append(int("".join(map(str, bits[k:k + 6])), 2))
    return "".join(chr(v + 63) for v in values)


def decode_sparse6_edges(data: str) -> tuple[int, np.ndarray, np.ndarray]:
    """Decode a sparse6 string into its number of vertices and arrays of edge
    ends, u < v, with each edge once even if the data repeats it.

    The data is a sequence of (b, x) pairs, with b one bit and x enough bits
    for n - 1. Keeping a current vertex v: b = 1 increments v, then x > v
    moves v to x, and otherwise gives the edge {x, v}. Padding is ignored, as
    is everything from the first pair in which x or the incremented v isn't a
    vertex. Each pair sets v to max(v + b, x), so after a pair, v minus the
    sum of the b's so far is the running maximum, from 0, of x minus the sum
    of the b's up to its pair: all the v's are found at once, without
    stepping through the pairs, and with memory linear in the length of the
    data rather than quadratic in n.
    """
    data = data.strip()
    if data.startswith(">>sparse6<<"):
        data = data[len(">>sparse6<<"):]
    if not data.startswith(":"):
        raise CertificateError("sparse6 data must start with ':'")
    values = np.frombuffer(data[1:].strip().encode(), dtype=np.uint8).astype(np.int64) - 63
    if not len(values) or values.min() < 0 or values.max() > 63:
        raise CertificateError("Invalid sparse6 data")
    head = values[:8].tolist()
    n, rest = decode_size(head)
    values = values[len(head) - len(rest):]
    k = max(1, (n - 1).bit_length())
    # The 6 bits of each value, most significant first, in (k + 1)-bit pairs
    bits = np.unpackbits(values.astype(np.uint8)[:, None], axis=1)[:, 2:].ravel()
    pairs = len(bits) // (k + 1)
    chunks = bits[:pairs * (k + 1)].reshape(pairs, k + 1)
    b = chunks[:, 0].astype(np.int64)
    x = np.zeros(pairs, dtype=np.int64)
    for i in range(1, k + 1):
        x = (x << 1) | chunks[:, i]
    climbs = np.cumsum(b)
    after = climbs + np.maximum.accumulate(np.maximum(x - climbs, 0))
    # v incremented by b, before it's compared with x
    v = np.concatenate([[0], after[:-1]]) + b
    out_of_range = np.flatnonzero((x >= n) | (v >= n))
    end = out_of_range[0] if len(out_of_range) else pairs
    x, v = x[:end], v[:end]
    if np.any(x == v):
        raise CertificateError("sparse6 data contains a loop")
    edges = x < v
    ends = np.unique(np.stack([x[edges], v[edges]], axis=1), axis=0).reshape(-1, 2)
    return n, ends[:, 0], ends[:, 1]


def decode_sparse6(data: str) -> list[int]:
    """Decode a sparse6 string into a list of adjacency bitsets."""
    n, u, v = decode_sparse6_edges(data)
    adj = [0] * n
    for a, b in zip(u.tolist(), v.tolist()):
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


def encode_sparse6(adj: list[int]) -> str:
    """Encode a list of adjacency bitsets as a sparse6 string."""
    n = len(adj)
    k = max(1, (n - 1).bit_length())
    edge_bits = []
    v = 0
    for high in range(n):
        for low in bits(adj[high] & ((1 << high) - 1)):
            if high == v:
                edge_bits.append([0, low])
            elif high == v + 1:
                edge_bits.append([1, low])
            else:
                edge_bits += [[1, high], [0, low]]
            v = high
    out = [b for flag, x in edge_bits for b in [flag] + [(x >> (k - 1 - i)) & 1 for i in range(k)]]
    padding = -len(out) % 6
    # Padding of 1s could otherwise decode as an extra edge {v + 1, n - 1}
    if k < 6 and n == 1 << k and padding >= k and v < n - 1:
        out.append(0)
    out += [1] * (-len(out) % 6)
    values = encode_size(n) + [int("".join(map(str, out[i:i + 6])), 2) for i in range(0, len(out), 6)]
    return ":" + "".join(chr(v + 63) for v in values)


def read_graph(cert: Mapping[str, Any]) -> list[int]:
    """Decode a graph witness in graph6 or sparse6 format."""
    decoders = {"graph6": decode_graph6, "sparse6": decode_sparse6}
    fmt = cert["witness"].get("format")
    if fmt not in decoders:
        raise CertificateError("Graph witnesses must use format: graph6 or sparse6")
    return decoders[fmt](read_witness_data(cert))


def read_graph_edges(cert: Mapping[str, Any]) -> tuple[int, np.ndarray, np.ndarray]:
    """Decode a graph witness in graph6 or sparse6 format into its number of
    vertices and arrays of edge ends, u < v. Unlike read_graph, this decodes
    sparse6 without adjacency bitsets, so large sparse graphs fit in memory."""
    if cert["witness"].get("format") == "sparse6":
        return decode_sparse6_edges(read_witness_data(cert))
    adj = read_graph(cert)
    return len(adj), *edge_arrays(adj)


def complement(adj: list[int]) -> list[int]:
    n = len(adj)
    full = (1 << n) - 1
    return [full & ~adj[v] & ~(1 << v) for v in range(n)]


def has_clique(adj: list[int], k: int) -> bool:
    """Check whether a graph has a clique with k vertices."""
    if k > 0 and not is_circulant(adj):
        # Renumbering the vertices gives an isomorphic graph, with the same
        # cliques, in which the colouring bound prunes more of the search
        adj = relabel(adj, degeneracy_order(adj))
    return any(clique_search(adj, candidates, needed) for candidates, needed in clique_roots(adj, k))


def degeneracy_order(adj: list[int]) -> list[int]:
    """The vertices, most connected first: the reverse of the order in which
    repeatedly removing a vertex of least degree among those left removes
    them. Colouring in this order tends to use few colours, and the clique
    search tries the last-coloured vertices, of least degree, first."""
    left = (1 << len(adj)) - 1
    removed = []
    while left:
        v = min(bits(left), key=lambda u: (adj[u] & left).bit_count())
        removed.append(v)
        left &= ~(1 << v)
    return removed[::-1]


def relabel(adj: list[int], order: list[int]) -> list[int]:
    """The graph with order[i] renumbered as vertex i."""
    position = {v: i for i, v in enumerate(order)}
    return [sum(1 << position[u] for u in bits(adj[v])) for v in order]


def clique_roots(adj: list[int], k: int) -> list[tuple[int, int]]:
    """Searches, as (candidates, needed) pairs, that between them find a
    k-clique if the graph has one."""
    if k <= 0:
        return [(0, 0)]
    if is_circulant(adj):
        # Vertex-transitive, so any clique can be moved to contain vertex 0
        return [(adj[0], k - 1)] if adj else []
    return [((1 << len(adj)) - 1, k)]


def clique_search(adj: list[int], candidates: int, needed: int) -> bool:
    """Check whether some `needed` vertices among `candidates` form a clique."""
    if needed <= 1:
        return needed <= 0 or candidates != 0
    if candidates.bit_count() < needed:
        return False
    return any(clique_search(adj, sub, needed - 1) for sub in clique_branches(adj, candidates, needed))


def clique_branches(adj: list[int], candidates: int, needed: int) -> Iterator[int]:
    """Split the search for a clique of `needed` vertices (at least 2) among
    `candidates` into searches for `needed - 1` vertices among each yielded set.

    Branch and bound with a greedy colouring bound (Tomita and Seki's MCQ):
    the candidates are split into colour classes, sets of pairwise
    non-adjacent vertices, so a clique among them has at most one vertex per
    class. Vertices are tried in reverse colouring order, each with its
    neighbours among the candidates not yet tried, and once those (coloured
    before the current vertex, plus it) use fewer colours than the clique
    needs, no clique can be completed.
    """
    order = []
    colors = []
    uncolored = candidates
    color = 0
    while uncolored:
        color += 1
        available = uncolored
        while available:
            low = available & -available
            v = low.bit_length() - 1
            available &= ~adj[v] & ~low
            uncolored &= ~low
            order.append(v)
            colors.append(color)
    for i in range(len(order) - 1, -1, -1):
        if colors[i] < needed:
            return
        v = order[i]
        yield candidates & adj[v]
        candidates &= ~(1 << v)


def is_circulant(adj: list[int]) -> bool:
    """Check whether i -> i + 1 (mod n) is an automorphism of the graph."""
    n = len(adj)
    full = (1 << n) - 1
    return all(((adj[i] << 1) | (adj[i] >> (n - 1))) & full == adj[(i + 1) % n] for i in range(n))


def bits(mask: int) -> list[int]:
    """List the positions of the set bits in mask."""
    out = []
    while mask:
        low = mask & -mask
        out.append(low.bit_length() - 1)
        mask ^= low
    return out


def girth(
    n: int, u: np.ndarray, v: np.ndarray, limit: float = float("inf"), roots: np.ndarray | None = None
) -> float:
    """Length of the shortest cycle of a simple graph given by arrays of edge
    ends, or infinity if it is acyclic. Cycles longer than limit aren't looked
    for: the result is exact if it is at most limit, and otherwise only known
    to be more than limit.

    Breadth-first search from each vertex: an edge within layer i closes a
    walk of length 2i + 1, and a vertex in layer i + 1 with two neighbors in
    layer i closes one of length 2i + 2. Each such walk contains a cycle at
    most that long, and every shortest cycle is found this way from one of
    its vertices. The searches run from 64 * words vertices at a time, as bits
    of a row of words per vertex, and the neighbors of a layer are found
    neighbor slot by slot, keeping the bits reached once (ones) and those
    reached at least twice (twos).

    The searches can be limited to some roots, such as one vertex in each
    orbit of a group of automorphisms (see automorphism_orbits). A search
    never finds less than the girth, and finds it from any vertex on a
    shortest cycle, which an automorphism moves to a shortest cycle through
    any other vertex of its orbit: so the result is the same.
    """
    if not len(u):
        return float("inf")
    ends = np.concatenate([u, v])
    degrees = np.bincount(ends, minlength=n)
    order = np.argsort(ends, kind="stable")
    slots = np.arange(len(ends)) - np.concatenate([[0], np.cumsum(degrees)[:-1]])[ends[order]]
    # Row j of the table holds each vertex's jth neighbor, or n, a vertex with
    # no bits, for vertices with fewer than j + 1 neighbors
    table = np.full((int(degrees.max()), n), n, dtype=np.int64)
    table[slots, ends[order]] = np.concatenate([v, u])[order]
    roots = np.arange(n) if roots is None else np.asarray(roots, dtype=np.int64)
    words = max(1, min(8, -(-len(roots) // 64)))
    reached, layer = (np.zeros((n + 1, words), dtype=np.uint64) for _ in range(2))
    ones, twos, both, neighbor = (np.empty((n, words), dtype=np.uint64) for _ in range(4))
    best = float("inf")
    for first in range(0, len(roots), 64 * words):
        batch = roots[first:first + 64 * words]
        positions = np.arange(len(batch))
        reached.fill(0)
        reached[batch, positions // 64] = np.left_shift(np.uint64(1), (positions % 64).astype(np.uint64))
        layer[:] = reached
        depth = 0
        while 2 * depth + 1 < best and 2 * depth + 1 <= limit:
            ones.fill(0)
            twos.fill(0)
            for row in table:
                np.take(layer, row, axis=0, out=neighbor)
                np.bitwise_and(ones, neighbor, out=both)
                twos |= both
                ones |= neighbor
            if np.any(np.bitwise_and(layer[:n], ones, out=both)):
                best = 2 * depth + 1
                break
            # The new layer, in place of ones
            new = np.bitwise_and(ones, np.bitwise_not(reached[:n], out=both), out=ones)
            if np.any(np.bitwise_and(twos, new, out=both)):
                best = 2 * depth + 2
            if not new.any():
                break
            reached[:n] |= new
            layer[:n] = new
            depth += 1
    return best


def read_permutation(line: str, n: int) -> np.ndarray:
    """A permutation of the vertices 0 to n - 1, written as the images of 0,
    1, ..., n - 1 in decimal, separated by whitespace."""
    words = line.split()
    if len(words) != n:
        raise CertificateError(f"An automorphism must give the images of all {n} vertices, not {len(words)}")
    try:
        images = np.array(words, dtype=np.int64)
    except (ValueError, OverflowError):
        raise CertificateError("An automorphism must be written as numbers in decimal")
    if images.min() < 0 or images.max() >= n or np.any(np.bincount(images, minlength=n) != 1):
        raise CertificateError("An automorphism must map the vertices one to one onto themselves")
    return images


def edge_keys(n: int, u: np.ndarray, v: np.ndarray) -> np.ndarray:
    """The edges given by arrays of ends as numbers min * n + max, sorted."""
    if n > 3_000_000_000:
        raise CertificateError(f"Automorphisms of graphs with {n} vertices can't be checked here")
    return np.sort(np.minimum(u, v) * n + np.maximum(u, v))


def is_automorphism(images: np.ndarray, n: int, u: np.ndarray, v: np.ndarray, keys: np.ndarray) -> bool:
    """Check whether a permutation of the vertices maps the edges, given by
    arrays of ends and their sorted edge_keys, onto themselves. A permutation
    maps distinct edges to distinct edges, so it's enough that the images, as
    a sorted list, are the edges."""
    return bool(np.array_equal(edge_keys(n, images[u], images[v]), keys))


def automorphism_orbits(n: int, generators: Iterator[np.ndarray]) -> np.ndarray:
    """One vertex, the least, in each orbit of the group generated by the
    given permutations of the vertices 0 to n - 1.

    The orbits are the connected components of the graph joining each vertex
    to its images. Union-find in rounds: join the roots of the two ends of
    each pair, the larger to the smaller, then point every vertex straight at
    its root by pointer jumping, until no pair joins two roots."""
    parent = np.arange(n)
    for images in generators:
        while True:
            a, b = parent, parent[images]
            joins = a != b
            if not joins.any():
                break
            np.minimum.at(parent, np.maximum(a[joins], b[joins]), np.minimum(a[joins], b[joins]))
            while True:
                jumped = parent[parent]
                if np.array_equal(jumped, parent):
                    break
                parent = jumped
    return np.flatnonzero(parent == np.arange(n))


def edge_arrays(adj: list[int]) -> tuple[np.ndarray, np.ndarray]:
    """The edges of a graph given by adjacency bitsets, as arrays of ends."""
    edges = [(u, v) for u in range(len(adj)) for v in bits(adj[u]) if u < v]
    ends = np.array(edges, dtype=np.int64).reshape(-1, 2)
    return ends[:, 0], ends[:, 1]


def check_simple(n: int, u: np.ndarray, v: np.ndarray) -> None:
    """Check that edges given by arrays of ends form a simple graph on n vertices."""
    if len(u) and (min(u.min(), v.min()) < 0 or max(u.max(), v.max()) >= n):
        raise CertificateError("Graph has an edge with an end that isn't a vertex")
    if np.any(u == v):
        raise CertificateError("Graph has a loop")
    keys = np.minimum(u, v) * n + np.maximum(u, v)
    if len(np.unique(keys)) != len(keys):
        raise CertificateError("Graph has a repeated edge")


def diameter_at_most(n: int, u: np.ndarray, v: np.ndarray, k: int) -> bool:
    """Check whether every two vertices of a graph, given by arrays of edge
    ends, are within distance k. Runs a breadth-first search from 512 vertices
    at a time, as bits of a word per vertex."""
    if n <= 1:
        return True
    ends = np.concatenate([u, v])
    degrees = np.bincount(ends, minlength=n)
    if not degrees.all():
        return False
    neighbors = np.concatenate([v, u])[np.argsort(ends, kind="stable")]
    starts = np.concatenate([[0], np.cumsum(degrees)[:-1]])
    words = 8
    batch = 64 * words
    for first in range(0, n, batch):
        roots = np.arange(first, min(first + batch, n))
        positions = roots - first
        reached = np.zeros((n, words), dtype=np.uint64)
        reached[roots, positions // 64] = np.left_shift(np.uint64(1), (positions % 64).astype(np.uint64))
        for _ in range(k):
            reached |= np.bitwise_or.reduceat(reached[neighbors], starts, axis=0)
        # Bits of the roots in this batch, which every vertex must have reached
        expected = np.zeros(batch, dtype=np.uint8)
        expected[:len(roots)] = 1
        expected = np.packbits(expected, bitorder="little").view(np.uint64)
        if np.any((reached & expected) != expected):
            return False
    return True


# Lines of the Hamming graph H(4,4), with vertices (x0, x1, x2, x3) numbered
# x0 + 4 x1 + 16 x2 + 64 x3: line 64 a + i varies coordinate a over 0 to 3,
# with the other coordinates, in increasing order, the base-4 digits of i.
HAMMING_LINES = np.array([
    [sum(((i >> 2 * j) & 3) << 2 * c for j, c in enumerate(c for c in range(4) if c != a)) + (t << 2 * a)
     for t in range(4)]
    for a in range(4) for i in range(64)
], dtype=np.int64)
HAMMING_LINES_MAGIC = b"H4LINE01"


def decode_hamming_lines(data: bytes) -> tuple[int, np.ndarray, np.ndarray]:
    """Decode a graph in hamming-lines format (see certificates/README.md),
    returning its number of vertices and arrays of edge ends."""
    if len(data) < 16 or data[:8] != HAMMING_LINES_MAGIC:
        raise CertificateError(f"hamming-lines witness must start with {HAMMING_LINES_MAGIC.decode()}")
    fibers = int.from_bytes(data[8:12], "little")
    clones = int.from_bytes(data[12:16], "little")
    lines = 256 * fibers
    if not 1 <= fibers <= 4096 or clones > lines:
        raise CertificateError(f"hamming-lines witness has {fibers} fibers and {clones} clones")
    width = (lines - 1).bit_length()
    count = lines + clones
    if len(data) != 16 + (count * width + 7) // 8:
        raise CertificateError(f"hamming-lines witness should have {16 + (count * width + 7) // 8} bytes, not {len(data)}")
    stream = np.unpackbits(np.frombuffer(data, dtype=np.uint8, offset=16), bitorder="little")
    if stream[count * width:].any():
        raise CertificateError("hamming-lines witness has padding bits that aren't 0")
    values = stream[:count * width].reshape(count, width).astype(np.int64) @ (np.int64(1) << np.arange(width))
    partners, sources = values[:lines], values[lines:]
    ids = np.arange(lines)
    if np.any(partners >= lines) or np.any(partners[np.minimum(partners, lines - 1)] != ids):
        raise CertificateError("hamming-lines partners must pair up the lines")
    if np.any(sources >= lines):
        raise CertificateError("hamming-lines clone source isn't a vertex of the base graph")
    vertices = 256 * (ids // 256)[:, None] + HAMMING_LINES[ids % 256]
    first = ids[ids < partners]
    u = np.repeat(vertices[first], 4, axis=1).ravel()
    v = np.tile(vertices[partners[first]], 4).ravel()
    # Each clone is joined to the neighbors of its source in the base graph
    base_degrees = np.bincount(np.concatenate([u, v]), minlength=lines)
    order = np.argsort(np.concatenate([u, v]), kind="stable")
    base_neighbors = np.concatenate([v, u])[order]
    base_starts = np.concatenate([[0], np.cumsum(base_degrees)])
    clone_u = np.repeat(lines + np.arange(clones), base_degrees[sources])
    clone_v = np.concatenate([base_neighbors[base_starts[s]:base_starts[s + 1]] for s in sources] or [np.zeros(0, np.int64)])
    return count, np.concatenate([u, clone_u]), np.concatenate([v, clone_v])


# Cayley graphs of metacyclic groups, given by the group and connection set
# rather than by their edges: the most vertices the eccentricity scan below
# will hold a byte of state for, so about this many bytes of memory.
MAX_CAYLEY_VERTICES = 4_000_000_000
# Elements scanned at a time. The scan's temporaries are proportional to this
# rather than to the group, so it sets what the search costs beyond the byte
# per element: about 300 MB at a group of four billion. Larger chunks only
# save numpy calls, and buy little: 1 << 22 checked that group 13% faster but
# 1.2 GB larger. Memory is the scarcer of the two, since a witness has about
# an hour to be checked, so this errs towards the smaller working set.
CAYLEY_CHUNK = 1 << 19


def is_integer(value: Any) -> bool:
    """Whether a value read from YAML is an integer, not a bool, which Python
    counts as an int."""
    return isinstance(value, int) and not isinstance(value, bool)


def read_cayley_metacyclic(cert: Mapping[str, Any]) -> tuple[int, int, int, list[tuple[int, int]]]:
    """Read a cayley-metacyclic witness (see certificates/README.md) and check
    that it gives a group and a connection set for a simple undirected Cayley
    graph: returning M, N, r and the connection set.

    The group is Z_M (x)_r Z_N with [x, y] * [u, v] = [(x + u) mod M,
    (y r^u + v) mod N], which this requires r^M = 1 (mod N) for: nothing
    weaker makes the product associative once M is at least 2."""
    data = cert["witness"].get("data")
    if not isinstance(data, dict):
        raise CertificateError("cayley-metacyclic witness needs data: a mapping with M, N, r and connection_set")
    missing = [key for key in ["M", "N", "r", "connection_set"] if key not in data]
    if missing:
        raise CertificateError(f"cayley-metacyclic witness is missing {', '.join(missing)}")
    if not all(is_integer(data[key]) and data[key] >= 1 for key in ["M", "N"]):
        raise CertificateError("cayley-metacyclic M and N must be positive integers")
    M, N = data["M"], data["N"]
    if not is_integer(data["r"]) or not 0 <= data["r"] < N:
        raise CertificateError(f"cayley-metacyclic r must be an integer with 0 <= r < N = {N}")
    r = data["r"]
    # 1 % N rather than 1, so that the trivial N = 1 isn't rejected
    if pow(r, M, N) != 1 % N:
        raise CertificateError(f"cayley-metacyclic needs r^M = 1 (mod N) for a group, but {r}^{M} = {pow(r, M, N)} (mod {N})")
    elements = data["connection_set"]
    if not isinstance(elements, list) or not all(
        isinstance(s, list) and len(s) == 2 and all(is_integer(c) for c in s) for s in elements
    ):
        raise CertificateError("cayley-metacyclic connection_set must be a list of [x, y] pairs of integers")
    S = [(u, v) for u, v in elements]
    if any(not 0 <= u < M or not 0 <= v < N for u, v in S):
        raise CertificateError(f"cayley-metacyclic connection_set has an element outside Z_{M} x Z_{N}")
    if len(set(S)) != len(S):
        raise CertificateError("cayley-metacyclic connection_set repeats an element")
    if (0, 0) in S:
        raise CertificateError("cayley-metacyclic connection_set must not contain the identity, which would be a loop")
    # [u, v]^-1 = [-u, -v r^-u], so that [u, v] * [u, v]^-1 = [0, 0]
    inverses = {((-u) % M, (-v * pow(r, (-u) % M, N)) % N) for u, v in S}
    if inverses != set(S):
        raise CertificateError("cayley-metacyclic connection_set must be closed under inverses, so that the graph is undirected")
    return M, N, r, S


def cayley_metacyclic_eccentricity_at_most(M: int, N: int, r: int, S: list[tuple[int, int]], k: int) -> bool:
    """Check whether every element of Z_M (x)_r Z_N is within distance k of the
    identity in the Cayley graph on the connection set S.

    A Cayley graph is vertex-transitive, since left multiplication by any group
    element is an automorphism, so every vertex has the same eccentricity and
    the diameter is the eccentricity of the identity. One search therefore
    settles the diameter, and the edges are never needed: element [x, y] is
    numbered x N + y, and its neighbor along [u, v] is [(x + u) mod M,
    (y r^u + v) mod N], where r^u mod N is a constant of the generator.

    Breadth-first search by levels, scanning the elements a chunk at a time, so
    that the memory is one byte per element and a bounded working set rather
    than a frontier that can hold a large share of the group."""
    n = M * N
    if n > MAX_CAYLEY_VERTICES:
        raise CertificateError(
            f"cayley-metacyclic witness has {n} elements, more than the {MAX_CAYLEY_VERTICES} that can be searched here"
        )
    if k >= np.iinfo(np.uint8).max:
        raise CertificateError(f"cayley-metacyclic witness needs a diameter below {np.iinfo(np.uint8).max}")
    # The step below multiplies two residues mod N in int64, so refuse an N
    # whose square could overflow rather than search the wrong graph
    if N * N > np.iinfo(np.int64).max:
        raise CertificateError(f"cayley-metacyclic witness has N = {N}, too large to multiply residues in 64 bits")
    # Distance from the identity plus one, so that 0 means not yet reached
    seen = np.zeros(n, dtype=np.uint8)
    seen[0] = 1
    reached = 1
    steps = [(u, pow(r, u, N), v) for u, v in S]
    for level in range(1, k + 1):
        if reached == n:
            break
        for start in range(0, n, CAYLEY_CHUNK):
            front = np.flatnonzero(seen[start:min(start + CAYLEY_CHUNK, n)] == level)
            if not front.size:
                continue
            x, y = np.divmod(front.astype(np.int64) + start, N)
            for u, power, v in steps:
                # x + u is below 2M, so one conditional subtraction reduces it.
                # out is the same array as the input, so the elements the
                # condition skips keep x + u; a separate output would leave
                # them uninitialised.
                shifted = x + u
                np.subtract(shifted, M, out=shifted, where=shifted >= M)
                image = shifted * N + (y * power + v) % N
                # Only elements not yet reached: writing over an earlier level
                # would expand them again and overstate their distance.
                seen[image[seen[image] == 0]] = level + 1
        before, reached = reached, int(np.count_nonzero(seen))
        if reached == before:
            break
    return reached == n
