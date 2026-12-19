"""Build the incidence graph of Benson's split Cayley hexagon H(16).

Reference: C. T. Benson, Canadian Journal of Mathematics 18 (1966),
Theorem 2, https://doi.org/10.4153/CJM-1966-109-8.
This is the generator of cage-10-12-upper-132860 (H(9)) with GF(11), GF(13)
and GF(16) added to the field table and the sparse6 header written in its
long form, for graphs of 258048 or more vertices. The routine supports
field orders 5, 7, 8, 9, 11, 13 and 16.

After the sparse6 line, each further line is an automorphism of the graph,
from the subgroup SL(3, q) of G_2(q) (see automorphisms below), in the
automorphism format of the cage checker.
"""
import itertools
import sys


def field_tables(order):
    """Use base-p polynomial coefficients, constant coefficient first."""
    # The extension moduli are t^3+t+1 for GF(8), t^2+1 for GF(9) and
    # t^4+t+1 for GF(16).
    prime, degree, low_terms = {
        5: (5, 1, 0), 7: (7, 1, 0), 8: (2, 3, 3), 9: (3, 2, 1),
        11: (11, 1, 0), 13: (13, 1, 0), 16: (2, 4, 3)
    }[order]
    digits = [
        [(x // prime**i) % prime for i in range(degree)]
        for x in range(order)
    ]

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


def projective_points(order, dimension):
    """Vector representatives whose first nonzero coordinate is 1."""
    for pivot in range(dimension):
        for tail in itertools.product(range(order), repeat=dimension-pivot-1):
            yield (0,)*pivot + (1,) + tail


def hexagon_lines(order):
    add, mul, negative, inverse = field_tables(order)

    def normalize(vector):
        scale = mul[inverse[next(x for x in vector if x)]]
        return tuple(scale[x] for x in vector)

    def add_multiple(left, scalar, right):
        scale = mul[scalar]
        return tuple(add[x][scale[y]] for x,y in zip(left,right))

    def is_null(point):
        a,b,c,d,e,f,g = point
        return add[add[mul[a][a]][mul[b][e]]][add[mul[c][f]][mul[d][g]]] == 0

    points = [p for p in projective_points(order, 7) if is_null(p)]
    point_id = {p:i for i,p in enumerate(points)}

    def directions(point):
        # A trace-zero Zorn matrix has diagonal (a,-a) and vector entries
        # (b,c,d) and (e,f,g). The first eight equations say point*r = 0.
        # Its kernel contains point itself. Intersect it with r[pivot]=0
        # to get a complementary 2-space, with one direction per line.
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
            if source is None:
                continue
            rows[h], rows[source] = rows[source], rows[h]
            scale = mul[inverse[rows[h][j]]]
            rows[h] = tuple(scale[x] for x in rows[h])
            for k, row in enumerate(rows):
                if k != h and row[j]:
                    rows[k] = add_multiple(row, negative[row[j]], rows[h])
            pivots.append(j)
        assert len(pivots) == 5
        basis = []
        for free in range(7):
            if free in pivots:
                continue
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
            # The span has one point at direction and q points at point+t*direction.
            # Only its least-indexed point emits this line.
            j = point_id[normalize(direction)]
            if j < i:
                continue
            line = [j]
            for t in range(order):
                j = point_id[normalize(add_multiple(point, t, direction))]
                if j < i:
                    break
                line.append(j)
            else:
                lines.append(tuple(sorted(line)))
    assert len(lines) == len(points) == sum(order**i for i in range(6))
    return points, sorted(lines)


def encode_incidence(lines):
    order = 2 * len(lines)
    assert order >= 63
    width = (order - 1).bit_length()
    if order <= 258047:
        output = bytearray(b":~")
        output.extend(63 + ((order >> shift) & 63) for shift in (12, 6, 0))
    else:
        output = bytearray(b":~~")
        output.extend(63 + ((order >> shift) & 63) for shift in (30, 24, 18, 12, 6, 0))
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
    for line, points in enumerate(lines, len(lines)):
        if line > last + 1:
            write((1 << width) | line)
            last = line
        for point in points:
            write(((line > last) << width) | point)
            last = line
    if size:
        padding = 6 - size
        output.append(63 + (buffer << padding) + (1 << padding) - 1)
    output.append(10)
    return bytes(output)

def automorphisms(order, points, lines):
    """Automorphisms of the incidence graph from the subgroup SL(3, q) of
    G_2(q): the point (a, v, w), with v = (b, c, d) and w = (e, f, g), maps to
    (a, A v, A^-T w) for A in SL(3, q), which is an automorphism of the split
    octonions in Zorn's vector-matrix form, so it maps points to points and
    lines to lines. Each is given as the vertex each vertex maps to, with the
    points numbered first, then the lines, as in encode_incidence."""
    add, mul, negative, inverse = field_tables(order)
    point_id = {p: i for i, p in enumerate(points)}
    line_id = {(line[0], line[1]): i for i, line in enumerate(lines, len(lines))}
    generators = [
        # v -> P v and w -> P w, for the cyclic permutation matrix P
        lambda a, b, c, d, e, f, g: (a, d, b, c, g, e, f),
        # v -> E v and w -> E^-T w, for E = I + E_12
        lambda a, b, c, d, e, f, g: (a, add[b][c], c, d, e, add[f][negative[e]], g),
        # v -> D v and w -> D^-1 w, for D = diag(t, 1/t, 1), t a generator of GF(16)*
        lambda a, b, c, d, e, f, g: (a, mul[2][b], mul[inverse[2]][c], d, mul[inverse[2]][e], mul[2][f], g),
    ]
    for generator in generators:
        image = []
        for point in points:
            mapped = generator(*point)
            scale = mul[inverse[next(x for x in mapped if x)]]
            image.append(point_id[tuple(scale[x] for x in mapped)])
        for line in lines:
            first, second = sorted(image[p] for p in line)[:2]
            image.append(line_id[first, second])
        yield image


if __name__ == "__main__":
    points, lines = hexagon_lines(16)
    sys.stdout.buffer.write(encode_incidence(lines))
    for image in automorphisms(16, points, lines):
        sys.stdout.write(" ".join(map(str, image)) + "\n")
