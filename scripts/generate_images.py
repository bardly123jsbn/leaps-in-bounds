"""Generate images of constructions for constants.

This is run on demand, not as part of the build, so that new images can be
reviewed before they're used:

    python scripts/generate_images.py                    # every family
    python scripts/generate_images.py ramsey cage        # some families
    python scripts/generate_images.py --sheet review.html

Images are written to assets/images/generated/, named by constant ID. To show
one on the site, point the constant's image to it in constants/constants.yml:

    ramsey-4-4:
      image:
        generated: ramsey-4-4.svg
        alt_text: "..."

Each renderer checks its construction before drawing it: against a
certificate's witness where there is one, and otherwise against the
constant's value. The --sheet option also writes a self-contained HTML page
showing each generated image next to the image the constant uses now.

Images are SVG drawn in a shared style: the larger side is SIZE pixels, with
strokes and colors from the constants below.
"""

import argparse
import base64
import functools
import html
import itertools
import math
import os
import pathlib
from fractions import Fraction
from typing import Any, Callable, Iterable, Sequence

import numpy as np
import yaml

from certificates.families.autocorrelation import (
    autoconvolution_supremum_check_witness,
    barnard_steinerberger_check_witness,
    max_autoconvolution,
    min_autocorrelation,
    read_heights,
    signed_autoconvolution_supremum_check_witness,
)
from certificates.families.binary_code import minimum_distance_from, orbit_closure as code_orbit_closure, read_codewords, read_symmetries as read_code_symmetries
from certificates.families.book_ramsey import largest_book
from certificates.families.cap_set import is_cap, read_ternary_points
from certificates.families.golomb import read_marks
from certificates.families.hadamard_maxdet import determinant
from certificates.families.isosceles_set import affine_dimension, is_isosceles_set, read_radical_points
from certificates.families.kissing_number import orbit_closure, read_symmetries, read_vectors
from certificates.families.matmul_rank import matmul_rank_check_witness, read_matrix as read_coefficients
from certificates.families.minimum_overlap import max_overlap, minimum_overlap_check_witness, read_steps
from certificates.families.multicolor_ramsey import has_monochromatic_triangle
from certificates.families.no_three_in_line import read_grid_points
from certificates.families.nonoverlapping_code import first_overlap, read_code
from certificates.families.ramsey_multiplicity import cayley_density, graph6_density, read_cayley
from certificates.families.rectilinear_crossing import orientation, read_integer_points, rectilinear_crossings
from certificates.families.schur import has_monochromatic_sum
from certificates.families.snake_in_the_box import is_snake, read_transitions, transition_vertices
from certificates.families.sorting_network import network_depth, read_comparators
from certificates.families.sphere_packing import read_periodic
from certificates.families.tammes import read_rational_vectors
from certificates.families.covering_code import covered_syndromes, read_words
from certificates.families.covering_design import covering_design_check_witness, read_blocks
from certificates.families.zarankiewicz import all_ones_rows, read_matrix
from certificates.geometry import no_three_collinear, read_points
from certificates.graphs import complement, diameter_at_most, edge_arrays, girth, read_graph
from certificates.loading import load_certificates
from certificates.values import Radical, parse_radical
from certificates.witness import read_witness_data, witness_lines
from utils import GENERATED_IMAGES_DIR

#########
# Style #
#########

SIZE = 300                 # pixels on the larger side
PAD = 6                    # pixels of margin
INK = "#343a40"            # outlines, text and containers
MUTED = "#ced4da"          # background cells and guides
FILL = "#dbe7f5"           # shapes being packed
EDGE = "#3a6ea5"           # their outlines, graph edges
FONT = "system-ui, -apple-system, 'Segoe UI', Roboto, sans-serif"
# Categorical colors, for colorings and states
PALETTE = ["#3a6ea5", "#e07b39", "#4a9a5b", "#b0457a", "#d4a72c", "#2a9d8f"]


def num(x: float) -> str:
    """A pixel coordinate, to 0.1 px."""
    s = f"{x:.1f}".rstrip("0").rstrip(".")
    return "0" if s == "-0" else s


def attrs(**kwargs: Any) -> str:
    """SVG attributes, with `_` in names written as `-` and floats rounded."""
    return "".join(
        f' {k.rstrip("_").replace("_", "-")}="{num(v) if isinstance(v, float) else v}"'
        for k, v in kwargs.items() if v is not None
    )


class Svg:
    """An SVG drawing in math coordinates (y up) of the box [xmin, xmax] ×
    [ymin, ymax], scaled so that its larger side is `size` pixels.

    Drawing methods return element strings, so elements can be grouped with
    `group` to share attributes; `add` puts them in the drawing.
    """

    def __init__(self, xmin: float, ymin: float, xmax: float, ymax: float, size: float = SIZE, pad: float = PAD) -> None:
        self.scale = size / max(xmax - xmin, ymax - ymin)
        self.xmin, self.ymax, self.pad = xmin, ymax, pad
        self.width = (xmax - xmin) * self.scale + 2 * pad
        self.height = (ymax - ymin) * self.scale + 2 * pad
        self.defs: list[str] = []
        self.elements: list[str] = []

    def x(self, x: float) -> float:
        return (x - self.xmin) * self.scale + self.pad

    def y(self, y: float) -> float:
        return (self.ymax - y) * self.scale + self.pad

    def points(self, pts: Iterable[Sequence[float]]) -> str:
        return " ".join(f"{num(self.x(p[0]))},{num(self.y(p[1]))}" for p in pts)

    def add(self, *elements: str) -> None:
        self.elements.extend(elements)

    def group(self, elements: Iterable[str], **kwargs: Any) -> str:
        return f"<g{attrs(**kwargs)}>{''.join(elements)}</g>"

    def line(self, p: Sequence[float], q: Sequence[float], **kwargs: Any) -> str:
        return f"<line{attrs(x1=self.x(p[0]), y1=self.y(p[1]), x2=self.x(q[0]), y2=self.y(q[1]), **kwargs)}/>"

    def polyline(self, pts: Iterable[Sequence[float]], **kwargs: Any) -> str:
        return f'<polyline points="{self.points(pts)}"{attrs(**kwargs)}/>'

    def polygon(self, pts: Iterable[Sequence[float]], **kwargs: Any) -> str:
        return f'<polygon points="{self.points(pts)}"{attrs(**kwargs)}/>'

    def circle(self, c: Sequence[float], r: float, **kwargs: Any) -> str:
        return f"<circle{attrs(cx=self.x(c[0]), cy=self.y(c[1]), r=r * self.scale, **kwargs)}/>"

    def rect(self, x: float, y: float, w: float, h: float, **kwargs: Any) -> str:
        """The rectangle [x, x + w] × [y, y + h]."""
        return f"<rect{attrs(x=self.x(x), y=self.y(y + h), width=w * self.scale, height=h * self.scale, **kwargs)}/>"

    def path(self, d: str, **kwargs: Any) -> str:
        return f'<path d="{d}"{attrs(**kwargs)}/>'

    def text(self, p: Sequence[float], s: Any, size: float, **kwargs: Any) -> str:
        """Text centered at p, `size` units high."""
        return (f"<text{attrs(x=self.x(p[0]), y=self.y(p[1]), font_size=size * self.scale, text_anchor='middle', dominant_baseline='central', **kwargs)}>"
                f"{html.escape(str(s))}</text>")

    def render(self) -> str:
        w, h = num(self.width), num(self.height)
        defs = f"<defs>{''.join(self.defs)}</defs>" if self.defs else ""
        return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">'
                f"{defs}{''.join(self.elements)}</svg>\n")


#########
# Data #
#########

_certificates: dict[str, dict[str, Any]] | None = None
_constants: dict[str, Any] | None = None


def certificates() -> dict[str, dict[str, Any]]:
    global _certificates
    if _certificates is None:
        _certificates = load_certificates()
    return _certificates


def witness(constant_id: str, bound: str) -> dict[str, Any] | None:
    """The strongest witness certificate for a bound on a constant, if any,
    leaving out generators, which aren't run to build the site."""
    certs = [c for c in certificates().values()
             if c["constant"] == constant_id and c["bound"] == bound and c["kind"] == "witness"
             and c["witness"].get("format") != "generator"]
    if not certs:
        return None
    return (max if bound == "lower" else min)(certs, key=lambda c: c["approx"])


def exact_value(constant_id: str) -> float | None:
    """A constant's exact value, if known, from _data/constants.yml (written
    by scripts/process_data.py)."""
    global _constants
    if _constants is None:
        with open("_data/constants.yml") as file:
            _constants = yaml.safe_load(file)
    value = _constants[constant_id].get("exact_value")
    return None if value is None else float(value["decimal_approx"])


def check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def adjacency(n: int, edges: Iterable[tuple[int, int]]) -> list[int]:
    """Bitmask adjacency lists, as used by scripts/certificates/graphs.py."""
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def edge_list(adj: list[int]) -> list[tuple[int, int]]:
    return [(u, v) for u in range(len(adj)) for v in range(u + 1, len(adj)) if adj[u] >> v & 1]


def on_circle(n: int, r: float = 1, start: float = 90) -> list[tuple[float, float]]:
    """n points evenly spaced counterclockwise on a circle, the first at
    angle `start` degrees."""
    return [(r * math.cos(math.radians(start + 360 * i / n)), r * math.sin(math.radians(start + 360 * i / n)))
            for i in range(n)]


##########
# Graphs #
##########

def draw_graph(pos: Sequence[tuple[float, float]], edges: Iterable[tuple[int, int]],
               edge_width: float = 1.5, vertex_radius: float = 4) -> Svg:
    """A graph drawing with vertices at pos (in a box about [-1, 1]²)."""
    m = 1.08
    svg = Svg(-m, -m, m, m)
    svg.add(svg.group((svg.line(pos[u], pos[v]) for u, v in edges),
                      stroke=EDGE, stroke_width=edge_width, stroke_linecap="round"))
    svg.add(svg.group((svg.circle(p, vertex_radius / svg.scale) for p in pos),
                      fill=INK, stroke="white", stroke_width=1))
    return svg


def lcf(n: int, jumps: Sequence[int]) -> list[tuple[int, int]]:
    """Edges of the cubic graph with LCF notation [jumps]^(n / len(jumps)):
    a Hamiltonian cycle plus a chord from each vertex i to i + jumps[i]."""
    edges = {(i, (i + 1) % n) for i in range(n)}
    for i in range(n):
        j = (i + jumps[i % len(jumps)]) % n
        edges.add((min(i, j), max(i, j)))
    return sorted(edges)


def petersen() -> tuple[list[tuple[float, float]], list[tuple[int, int]]]:
    """The Petersen graph: an outer pentagon, spokes and an inner pentagram."""
    pos = on_circle(5) + on_circle(5, 0.5)
    edges = ([(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
             + [(5 + i, 5 + (i + 2) % 5) for i in range(5)])
    return pos, edges


def robertson() -> tuple[list[tuple[float, float]], list[tuple[int, int]]]:
    """The Robertson graph, the (4, 5)-cage: a 19-cycle plus chords."""
    chords = [(0, 4), (0, 7), (1, 9), (1, 12), (2, 6), (2, 14), (3, 8), (3, 11), (4, 15), (5, 13),
              (5, 17), (6, 10), (7, 16), (8, 13), (9, 17), (10, 15), (11, 18), (12, 16), (14, 18)]
    return on_circle(19), [(i, (i + 1) % 19) for i in range(19)] + chords


def hoffman_singleton() -> tuple[list[tuple[float, float]], list[tuple[int, int]]]:
    """The Hoffman–Singleton graph, the (7, 5)-cage: five pentagons P_h and
    five pentagrams Q_i, with vertex j of P_h joined to vertex hi + j of Q_i.
    The pentagons and pentagrams alternate around a ring."""
    centers = on_circle(10, 0.82)
    pos, edges = [], []
    for kind, step in ((0, 1), (1, 2)):  # pentagons, then pentagrams
        for h in range(5):
            cx, cy = centers[2 * h + kind]
            pos += [(cx + x, cy + y) for x, y in on_circle(5, 0.15, 90 + 36 * (2 * h + kind))]
            edges += [(25 * kind + 5 * h + j, 25 * kind + 5 * h + (j + step) % 5) for j in range(5)]
    edges += [(5 * h + j, 25 + 5 * i + (h * i + j) % 5) for h in range(5) for i in range(5) for j in range(5)]
    return pos, edges


def balaban_11_cage() -> tuple[list[tuple[float, float]], list[tuple[int, int]]]:
    """The Balaban 11-cage, cut from the Tutte 12-cage (LCF
    [17, 27, -13, -59, -35, 35, -11, 13, -53, 53, -27, 21, 57, 11, -21, -57, 59, -17]^7):
    remove an edge and its four neighboring vertices, then smooth away the
    vertices left with degree 2. The rest keep their order around the circle."""
    n = 126
    nbrs: list[set[int]] = [set() for _ in range(n)]
    for u, v in lcf(n, [17, 27, -13, -59, -35, 35, -11, 13, -53, 53, -27, 21, 57, 11, -21, -57, 59, -17]):
        nbrs[u].add(v)
        nbrs[v].add(u)
    removed = {0, 1} | nbrs[0] | nbrs[1]
    for v in removed:
        for u in nbrs[v] - removed:
            nbrs[u].discard(v)
    for v in range(n):
        if v not in removed and len(nbrs[v]) == 2:
            a, b = nbrs[v]
            nbrs[a] = nbrs[a] - {v} | {b}
            nbrs[b] = nbrs[b] - {v} | {a}
            removed.add(v)
    keep = [v for v in range(n) if v not in removed]
    index = {v: i for i, v in enumerate(keep)}
    return on_circle(len(keep)), sorted({tuple(sorted((index[u], index[v]))) for u in keep for v in nbrs[u]})


def cage_graph(k: int, g: int) -> tuple[list[tuple[float, float]], list[tuple[int, int]]] | None:
    """A drawing of the (k, g)-cage, for the cages drawn so far."""
    if g in (3, 4) and k > 7:  # denser drawings are a blur
        return None
    if g == 3:  # complete graph
        n = k + 1
        return on_circle(n), [(u, v) for u in range(n) for v in range(u + 1, n)]
    if g == 4:  # complete bipartite graph, in two columns
        pos = [(-0.6, 1 - 2 * i / (k - 1)) for i in range(k)] + [(0.6, 1 - 2 * i / (k - 1)) for i in range(k)]
        return pos, [(u, k + v) for u in range(k) for v in range(k)]
    if (k, g) == (3, 5):
        return petersen()
    if (k, g) == (4, 5):
        return robertson()
    if (k, g) == (7, 5):
        return hoffman_singleton()
    if (k, g) == (3, 11):
        return balaban_11_cage()
    lcfs = {6: (14, [5, -5]), 7: (24, [12, 7, -7]), 8: (30, [-13, -9, 7, -7, 9, 13]),
            10: (70, [-29, -19, -13, 13, 21, -27, 27, 33, -13, 13, 19, -21, -33, 29])}  # the Harries graph
    if k == 3 and g in lcfs:
        n, jumps = lcfs[g]
        return on_circle(n), lcf(n, jumps)
    return None


def render_cage(constant_id: str, k: int, g: int) -> Svg | None:
    graph = cage_graph(k, g)
    if graph is None:
        return None
    pos, edges = graph
    adj = adjacency(len(pos), edges)
    check(all(bin(a).count("1") == k for a in adj), f"{constant_id}: not {k}-regular")
    check(girth(len(adj), *edge_arrays(adj)) == g, f"{constant_id}: girth is not {g}")
    check(len(pos) == exact_value(constant_id), f"{constant_id}: {len(pos)} vertices is not the cage's order")
    n = len(pos)
    edge_width, vertex_radius = (2, 5) if n <= 10 else (1.5, 3.5) if n <= 30 else (0.75, 2.5) if n <= 70 else (0.6, 2)
    return draw_graph(pos, edges, edge_width=edge_width, vertex_radius=vertex_radius)


def render_degree_diameter(constant_id: str, d: int, k: int) -> Svg | None:
    if (d, k) != (3, 2):
        return None
    pos, edges = petersen()
    adj = adjacency(len(pos), edges)
    check(max(bin(a).count("1") for a in adj) <= d, f"{constant_id}: degree above {d}")
    check(diameter_at_most(len(adj), *edge_arrays(adj), k), f"{constant_id}: diameter above {k}")
    check(len(pos) == exact_value(constant_id), f"{constant_id}: {len(pos)} vertices is not the value")
    return draw_graph(pos, edges, edge_width=2, vertex_radius=5)


def render_ramsey(constant_id: str, r: int, s: int) -> Svg | None:
    """A two-coloring of the edges of a complete graph with no monochromatic
    K_r in the first color (edges of the witness graph) or K_s in the second
    (non-edges), drawn with the vertices on a circle."""
    if (r, s) == (3, 3):  # the 5-cycle and its complement
        adj = adjacency(5, [(i, (i + 1) % 5) for i in range(5)])
    else:
        cert = witness(constant_id, "lower")
        if cert is None:
            return None
        adj = read_graph(cert)
        if len(adj) > 20:  # denser drawings are a blur
            return None
    return draw_two_coloring(adj)


def draw_two_coloring(adj: list[int]) -> Svg:
    """The edges of a complete graph colored by a graph: its edges in the
    first color and its non-edges in the second, with the vertices on a
    circle."""
    n = len(adj)
    pos = on_circle(n)
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
    first = [(u, v) for u, v in pairs if adj[u] >> v & 1]
    second = [(u, v) for u, v in pairs if not adj[u] >> v & 1]
    width = 2 if n <= 10 else 1 if n <= 20 else 0.5
    m = 1.08
    svg = Svg(-m, -m, m, m)
    svg.add(svg.group((svg.line(pos[u], pos[v]) for u, v in second), stroke=PALETTE[1], stroke_width=width))
    svg.add(svg.group((svg.line(pos[u], pos[v]) for u, v in first), stroke=PALETTE[0], stroke_width=width))
    radius = 5 if n <= 10 else 3.5 if n <= 20 else 2.5
    svg.add(svg.group((svg.circle(p, radius / svg.scale) for p in pos), fill=INK, stroke="white", stroke_width=1))
    return svg


def render_book_ramsey(constant_id: str, m: int, n: int) -> Svg | None:
    """A two-coloring of the edges of K_{R-1} with no book B_m in the first
    color (edges of the witness graph) and no B_n in the second, for the
    constants known exactly."""
    value = exact_value(constant_id)
    cert = witness(constant_id, "lower")
    if value is None or cert is None:
        return None
    adj = read_graph(cert)
    if len(adj) > 20:  # denser drawings are a blur
        return None
    check(len(adj) == value - 1, f"{constant_id}: {len(adj)} vertices is not the value minus 1")
    check(largest_book(adj) < m, f"{constant_id}: the first color contains B_{m}")
    check(largest_book(complement(adj)) < n, f"{constant_id}: the second color contains B_{n}")
    return draw_two_coloring(adj)


def render_multicolor_ramsey(constant_id: str, k: int) -> Svg | None:
    """A coloring of the edges of a complete graph with k colors and no
    monochromatic triangle, as one drawing per color with the vertices on a
    circle, since all the colors together are a blur."""
    cert = witness(constant_id, "lower")
    if cert is None or cert["witness"].get("format") != "edge-coloring":
        return None
    colors = "".join(read_witness_data(cert).split())
    n = round((1 + math.sqrt(1 + 8 * len(colors))) / 2)
    check(n * (n - 1) // 2 == len(colors), f"{constant_id}: not the edges of a complete graph")
    check(not has_monochromatic_triangle(n, colors), f"{constant_id}: coloring has a monochromatic triangle")
    if n > 20 or k > len(PALETTE):  # denser drawings are a blur
        return None
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
    m, gap = 1.08, 0.3
    step = 2 * m + gap
    svg = Svg(-m, -m, -m + k * step - gap, m)
    width = 2 if n <= 10 else 1.2
    radius = 5 if n <= 10 else 3.5
    for i in range(k):
        pos = [(x + i * step, y) for x, y in on_circle(n)]
        edges = [pair for pair, c in zip(pairs, colors) if int(c, 36) == i]
        svg.add(svg.group((svg.line(pos[u], pos[v]) for u, v in edges), stroke=PALETTE[i], stroke_width=width))
        svg.add(svg.group((svg.circle(p, radius / svg.scale) for p in pos), fill=INK, stroke="white", stroke_width=1))
    return svg


#############
# Colorings #
#############

def render_van_der_waerden(constant_id: str, r: int, k: int) -> Svg | None:
    """A coloring of 1, ..., W - 1 with no monochromatic k-term arithmetic
    progression, as rows of colored cells."""
    cert = witness(constant_id, "lower")
    if cert is None:
        return None
    colors = "".join(read_witness_data(cert).split())
    return draw_coloring(colors)


def render_schur(constant_id: str, k: int, weak: bool) -> Svg | None:
    """A coloring of 1, ..., S(k) (or WS(k)) with no monochromatic solution
    to x + y = z (with x ≠ y for WS), as rows of colored cells."""
    cert = witness(constant_id, "lower")
    if cert is None or k < 2:
        return None
    colors = "".join(read_witness_data(cert).split())
    check(not has_monochromatic_sum(colors, weak), f"{constant_id}: coloring has a monochromatic sum")
    return draw_coloring(colors)


def draw_coloring(colors: str) -> Svg | None:
    """A coloring of 1, ..., n (one digit per integer) as rows of colored
    cells, numbered if there are only a few."""
    n = len(colors)
    if n > 300:
        return None
    per_row = n if n <= 40 else math.ceil(math.sqrt(n * 4))
    rows = math.ceil(n / per_row)
    gap = 0.12
    svg = Svg(0, -0.6 if n <= 12 else 0, per_row, rows, size=max(SIZE, min(600, 30 * per_row)))
    cells: dict[str, list[str]] = {}
    for i, c in enumerate(colors):
        x, y = i % per_row, rows - 1 - i // per_row
        cells.setdefault(c, []).append(svg.rect(x + gap / 2, y + gap / 2, 1 - gap, 1 - gap))
    for c in sorted(cells):
        svg.add(svg.group(cells[c], fill=PALETTE[int(c)]))
    if n <= 12:
        svg.add(svg.group((svg.text((i + 0.5, -0.3), i + 1, 0.4) for i in range(n)), fill=INK, font_family=FONT))
    return svg


############
# Packings #
############

def render_circle_in_equilateral(constant_id: str, n: int) -> Svg | None:
    """The witness packing of n unit circles in an equilateral triangle."""
    cert = witness(constant_id, "upper")
    if cert is None:
        return None
    s = cert["approx"]
    centers = [(float(x), float(y)) for x, y in read_points(read_witness_data(cert))]
    h = s * math.sqrt(3) / 2
    svg = Svg(0, 0, s, h)
    svg.add(svg.group((svg.circle(c, 1) for c in centers), fill=FILL, stroke=EDGE, stroke_width=1.5))
    svg.add(svg.polygon([(0, 0), (s, 0), (s / 2, h)], fill="none", stroke=INK, stroke_width=2, stroke_linejoin="round"))
    return svg


def render_circle_in_square(constant_id: str, n: int) -> Svg | None:
    """The witness packing of n unit circles in a square."""
    cert = witness(constant_id, "upper")
    if cert is None:
        return None
    s = cert["approx"]
    centers = [(float(x), float(y)) for x, y in read_points(read_witness_data(cert))]
    svg = Svg(0, 0, s, s)
    svg.add(svg.group((svg.circle(c, 1) for c in centers), fill=FILL, stroke=EDGE, stroke_width=1.5))
    svg.add(svg.polygon([(0, 0), (s, 0), (s, s), (0, s)], fill="none", stroke=INK, stroke_width=2, stroke_linejoin="round"))
    return svg


def render_circle_in_circle(constant_id: str, n: int) -> Svg | None:
    """The witness packing of n unit circles in a circle."""
    cert = witness(constant_id, "upper")
    if cert is None:
        return None
    r = cert["approx"]
    centers = [(float(x), float(y)) for x, y in read_points(read_witness_data(cert))]
    svg = Svg(-r, -r, r, r)
    svg.add(svg.group((svg.circle(c, 1) for c in centers), fill=FILL, stroke=EDGE, stroke_width=1.5))
    svg.add(svg.circle((0, 0), r, fill="none", stroke=INK, stroke_width=2))
    return svg


def render_heilbronn(constant_id: str, n: int, region: str) -> Svg | None:
    """The witness points in the square or triangle, with the smallest
    triangles they form shaded. The triangle is drawn equilateral, by the
    affine map that takes (1, 0) and (0, 1) to its corners, which scales every
    area by the same factor."""
    cert = witness(constant_id, "lower")
    if cert is None:
        return None
    points = [(x.terms.get(1, Fraction(0)), y.terms.get(1, Fraction(0))) for x, y in read_points(read_witness_data(cert))]
    check(len(points) == n, f"{constant_id}: expected {n} points")
    areas = {}
    for i, j, k in itertools.combinations(range(n), 3):
        (px, py), (qx, qy), (rx, ry) = points[i], points[j], points[k]
        areas[i, j, k] = abs((qx - px) * (ry - py) - (rx - px) * (qy - py)) / 2
    least = min(areas.values())
    check(float(least * (2 if region == "triangle" else 1)) >= cert["approx"] * (1 - 1e-12),
          f"{constant_id}: smallest triangle below the bound")
    # Triangles tied for the smallest, up to the rounding of the coordinates
    smallest = [t for t, a in areas.items() if a <= least * (1 + 1e-9)]
    if region == "triangle":
        h = math.sqrt(3) / 2
        place = lambda p: (float(p[0]) + float(p[1]) / 2, float(p[1]) * h)
        svg = Svg(0, 0, 1, h)
        outline = [(0, 0), (1, 0), (0.5, h)]
    else:
        place = lambda p: (float(p[0]), float(p[1]))
        svg = Svg(0, 0, 1, 1)
        outline = [(0, 0), (1, 0), (1, 1), (0, 1)]
    pos = [place(p) for p in points]
    # Outlines get cluttered with many points, so only shade those
    style = (dict(fill=FILL, fill_opacity=0.55, stroke=EDGE, stroke_width=1, stroke_linejoin="round") if n <= 12
             else dict(fill=EDGE, fill_opacity=0.12))
    svg.add(svg.group((svg.polygon([pos[i] for i in t]) for t in smallest), **style))
    svg.add(svg.polygon(outline, fill="none", stroke=INK, stroke_width=2, stroke_linejoin="round"))
    radius = 0.022 if n <= 12 else 0.016
    svg.add(svg.group((svg.circle(p, radius) for p in pos), fill=INK))
    return svg


def disk_covering(n: int) -> tuple[float, list[tuple[float, float]]] | None:
    """The known optimal coverings of the unit disk by n equal disks with
    simple coordinates: the radius and the centers."""
    if n == 3:
        return math.sqrt(3) / 2, on_circle(3, 1 / 2, start=0)
    if n == 4:
        return math.sqrt(2) / 2, [(x / 2, y / 2) for x, y in [(1, 1), (-1, 1), (-1, -1), (1, -1)]]
    if n == 7:
        return 1 / 2, [(0, 0)] + on_circle(6, math.sqrt(3) / 2, start=0)
    return None


def render_disk_covering(constant_id: str, n: int) -> Svg | None:
    """A covering of the unit disk by n disks of the optimal radius."""
    covering = disk_covering(n)
    value = exact_value(constant_id)
    if covering is None or value is None:
        return None
    r, centers = covering
    check(len(centers) == n and math.isclose(r, value, rel_tol=1e-6), f"{constant_id}: the covering doesn't match the value")
    # Every point of a fine grid in the unit disk, and of its boundary, is covered
    samples = [(i / 200, j / 200) for i in range(-200, 201) for j in range(-200, 201) if i * i + j * j <= 200 * 200]
    samples += on_circle(3600)
    check(all(min(math.dist(p, c) for c in centers) <= r + 1e-9 for p in samples), f"{constant_id}: the disks don't cover the unit disk")
    m = max(math.hypot(*c) + r for c in centers)
    svg = Svg(-m, -m, m, m)
    svg.add(svg.circle((0, 0), 1, fill=MUTED, fill_opacity=0.5))
    svg.add(svg.group((svg.circle(c, r) for c in centers), fill=FILL, fill_opacity=0.55, stroke=EDGE, stroke_width=1.5))
    svg.add(svg.circle((0, 0), 1, fill="none", stroke=INK, stroke_width=2))
    svg.add(svg.group((svg.circle(c, 2.5 / svg.scale) for c in centers), fill=EDGE))
    return svg


Square = tuple[float, float, float]  # center x, center y, angle in degrees


def square_corners(sq: Square) -> list[tuple[float, float]]:
    cx, cy, angle = sq
    t = math.radians(angle)
    return [(cx + (dx * math.cos(t) - dy * math.sin(t)) / 2, cy + (dx * math.sin(t) + dy * math.cos(t)) / 2)
            for dx, dy in [(-1, -1), (1, -1), (1, 1), (-1, 1)]]


def overlap(a: list[tuple[float, float]], b: list[tuple[float, float]], eps: float = 1e-9) -> bool:
    """Whether two convex polygons have overlapping interiors (separating
    axis test)."""
    for poly in (a, b):
        for (x1, y1), (x2, y2) in zip(poly, poly[1:] + poly[:1]):
            nx, ny = y2 - y1, x1 - x2
            pa = [nx * x + ny * y for x, y in a]
            pb = [nx * x + ny * y for x, y in b]
            if max(pa) <= min(pb) + eps or max(pb) <= min(pa) + eps:
                return False
    return True


def square_packing(n: int) -> tuple[float, list[Square]]:
    """A packing of n unit squares in the smallest square, for the cases
    drawn so far: side ⌈√n⌉ when that's optimal, in a grid, and n = 5."""
    if n == 5:
        s = 2 + 1 / math.sqrt(2)
        return s, [(0.5, 0.5, 0), (s - 0.5, 0.5, 0), (0.5, s - 0.5, 0), (s - 0.5, s - 0.5, 0), (s / 2, s / 2, 45)]
    k = math.ceil(math.sqrt(n))
    return k, [(i % k + 0.5, k - 1 - i // k + 0.5, 0) for i in range(n)]


def render_square_packing(constant_id: str, n: int) -> Svg | None:
    s, squares = square_packing(n)
    value = exact_value(constant_id)
    if value is None or abs(s - value) > 1e-6:
        return None
    corners = [square_corners(sq) for sq in squares]
    check(all(-1e-9 <= c <= s + 1e-9 for poly in corners for p in poly for c in p), f"{constant_id}: square outside container")
    check(not any(overlap(a, b) for a, b in itertools.combinations(corners, 2)), f"{constant_id}: squares overlap")
    svg = Svg(0, 0, s, s)
    width = 1.5 if s <= 5 else 1
    svg.add(svg.group((svg.polygon(poly) for poly in corners), fill=FILL, stroke=EDGE, stroke_width=width, stroke_linejoin="round"))
    svg.add(svg.rect(0, 0, s, s, fill="none", stroke=INK, stroke_width=2))
    return svg


def render_kissing_number(constant_id: str, n: int) -> Svg | None:
    """Unit spheres touching a central one: in dimensions 1 and 2 as circles,
    in dimension 3 as shaded balls in perspective-free projection."""
    cert = witness(constant_id, "lower")
    if cert is None or n > 3:
        return None
    vectors = read_vectors(read_witness_data(cert))
    if "symmetries" in cert["witness"]:
        vectors = orbit_closure(vectors, read_symmetries(cert["witness"]["symmetries"], len(vectors[0])), 1000)
    check(len(vectors) == exact_value(constant_id), f"{constant_id}: witness isn't optimal")
    # Coordinates in an orthonormal basis of their span, padded to 3D
    basis: list[list[float]] = []
    for v in vectors:
        w = [float(x) for x in v]
        for b in basis:
            dot = sum(x * y for x, y in zip(w, b))
            w = [x - dot * y for x, y in zip(w, b)]
        norm = math.sqrt(sum(x * x for x in w))
        if norm > 1e-9:
            basis.append([x / norm for x in w])
    centers = []
    for v in vectors:
        coords = [sum(x * y for x, y in zip(v, b)) for b in basis] + [0] * (3 - len(basis))
        norm = math.sqrt(sum(x * x for x in coords))
        centers.append([2 * x / norm for x in coords])
    if n == 1:
        centers = [(x, 0, 0) for x, _, _ in centers]
    if n <= 2:
        m = 3.02
        svg = Svg(-m, -1.02 if n == 1 else -m, m, 1.02 if n == 1 else m)
        svg.add(svg.circle((0, 0), 1, fill=PALETTE[1], fill_opacity=0.35, stroke=PALETTE[1], stroke_width=1.5))
        svg.add(svg.group((svg.circle(c[:2], 1) for c in centers), fill=FILL, stroke=EDGE, stroke_width=1.5))
        return svg
    # Rotate for a view that shows the structure, then draw back to front
    def rotate(p: Sequence[float], axis: int, degrees: float) -> list[float]:
        t = math.radians(degrees)
        i, j = [a for a in range(3) if a != axis]
        q = list(p)
        q[i], q[j] = p[i] * math.cos(t) - p[j] * math.sin(t), p[i] * math.sin(t) + p[j] * math.cos(t)
        return q
    balls = [(rotate(rotate(c, 2, 20), 0, -25), "outer") for c in centers] + [([0, 0, 0], "center")]
    balls.sort(key=lambda b: -b[0][1])  # y is depth: larger is farther
    m = 3.02
    svg = Svg(-m, -m, m, m)
    for name, light, color in [("outer", FILL, "#7f9fc6"), ("center", "#f6dcc8", PALETTE[1])]:
        svg.defs.append(f'<radialGradient id="{name}" cx="0.35" cy="0.3" r="0.75">'
                        f'<stop offset="0" stop-color="white"/><stop offset="0.45" stop-color="{light}"/>'
                        f'<stop offset="1" stop-color="{color}"/></radialGradient>')
    svg.add(svg.group((svg.circle((p[0], p[2]), 1, fill=f"url(#{name})") for p, name in balls),
                      stroke=INK, stroke_width=0.75, stroke_opacity=0.6, fill_opacity=0.9))
    return svg


def render_sphere_packing(constant_id: str, n: int) -> Svg | None:
    """The witness packing of balls in dimensions 1 to 3: intervals on a line,
    disks in a window of the plane, or a cluster of balls about one center,
    shaded in perspective-free projection."""
    cert = witness(constant_id, "lower")
    if cert is None or n > 3:
        return None
    gram, translates = read_periodic(read_witness_data(cert), n)
    m = float(Fraction(str(cert["witness"]["min_norm"])))
    basis = np.linalg.cholesky(np.array(gram, dtype=float)).T  # columns: basis vectors
    r = math.sqrt(m) / 2
    span = range(-8, 9)
    centers = [basis @ (np.array(v, dtype=float) + np.array(t, dtype=float))
               for v in itertools.product(span, repeat=n) for t in translates]
    if n == 1:
        xs = sorted(c[0] for c in centers if abs(c[0]) <= 4 * r + 1e-9)
        check(all(b - a >= 2 * r - 1e-9 for a, b in zip(xs, xs[1:])), f"{constant_id}: intervals overlap")
        w = 5 * r
        svg = Svg(-w, -r, w, r)
        svg.add(svg.group((svg.rect(x - r, -r * 0.35, 2 * r, r * 0.7, rx=r * 0.15 * svg.scale) for x in xs),
                          fill=FILL, stroke=EDGE, stroke_width=1.5))
        svg.add(svg.group((svg.circle((x, 0), r * 0.06) for x in xs), fill=EDGE))
        return svg
    if n == 2:
        w = 4.5 * r
        pts = [c for c in centers if abs(c[0]) <= w + r and abs(c[1]) <= w + r]
        svg = Svg(-w, -w, w, w)
        svg.defs.append(f'<clipPath id="window"><rect{attrs(x=svg.x(-w), y=svg.y(w), width=2 * w * svg.scale, height=2 * w * svg.scale)}/></clipPath>')
        svg.add(svg.group((svg.circle(c, r) for c in pts), fill=FILL, stroke=EDGE, stroke_width=1.5, clip_path="url(#window)"))
        svg.add(svg.rect(-w, -w, 2 * w, 2 * w, fill="none", stroke=INK, stroke_width=2))
        return svg
    # A center and its first three shells (12, 6 and 24 balls in the
    # face-centered cubic lattice), viewed obliquely
    pts = [c for c in centers if np.linalg.norm(c) <= 2 * math.sqrt(3) * r + 1e-9]
    check(len(pts) == 43, f"{constant_id}: expected the 43 balls of the face-centered cubic lattice's first shells")
    def rotate(p: Sequence[float], axis: int, degrees: float) -> list[float]:
        t = math.radians(degrees)
        i, j = [a for a in range(3) if a != axis]
        q = list(p)
        q[i], q[j] = p[i] * math.cos(t) - p[j] * math.sin(t), p[i] * math.sin(t) + p[j] * math.cos(t)
        return q
    balls = [rotate(rotate(list(c), 2, 20), 0, -25) for c in pts]
    balls.sort(key=lambda p: -p[1])  # y is depth: larger is farther
    w = 5.02 * r
    svg = Svg(-w, -w, w, w)
    svg.defs.append('<radialGradient id="ball" cx="0.35" cy="0.3" r="0.75">'
                    f'<stop offset="0" stop-color="white"/><stop offset="0.45" stop-color="{FILL}"/>'
                    '<stop offset="1" stop-color="#7f9fc6"/></radialGradient>')
    svg.add(svg.group((svg.circle((p[0], p[2]), r, fill="url(#ball)") for p in balls),
                      stroke=INK, stroke_width=0.75, stroke_opacity=0.6))
    return svg


##########
# Strings #
##########

def render_superpermutation(constant_id: str, n: int) -> Svg | None:
    """A shortest known superpermutation, with brackets under each
    permutation it contains."""
    cert = witness(constant_id, "upper")
    if cert is None or n < 2 or n > 4:
        return None
    s = "".join(read_witness_data(cert).split())
    starts = [i for i in range(len(s) - n + 1) if sorted(s[i:i + n]) == [str(d) for d in range(1, n + 1)]]
    check(len({s[i:i + n] for i in starts}) == math.factorial(n), f"{constant_id}: missing permutations")
    check(len(s) == exact_value(constant_id), f"{constant_id}: witness isn't optimal")
    lanes: list[int] = []  # end of the last bracket in each lane
    brackets = []
    for i in starts:
        lane = next((j for j, end in enumerate(lanes) if end <= i), len(lanes))
        if lane == len(lanes):
            lanes.append(0)
        lanes[lane] = i + n
        brackets.append((i, lane))
    depth = 0.3 + 0.35 * len(lanes)
    svg = Svg(0, -depth, len(s), 1.1, size=max(SIZE, min(640, 22 * len(s))))
    svg.add(svg.group((svg.rect(i + 0.05, 0.05, 0.9, 0.9, fill=PALETTE[int(c) - 1], fill_opacity=0.25) for i, c in enumerate(s))))
    svg.add(svg.group((svg.text((i + 0.5, 0.5), c, 0.6) for i, c in enumerate(s)), fill=INK, font_family=FONT))
    svg.add(svg.group((svg.polyline([(i + 0.15, -0.2 - 0.35 * lane + 0.12), (i + 0.15, -0.2 - 0.35 * lane),
                                      (i + n - 0.15, -0.2 - 0.35 * lane), (i + n - 0.15, -0.2 - 0.35 * lane + 0.12)])
                       for i, lane in brackets), fill="none", stroke=EDGE, stroke_width=1.5))
    return svg


##########
# Rulers #
##########

def render_golomb_ruler(constant_id: str, n: int) -> Svg | None:
    """The shortest known Golomb ruler with n marks. For a few marks, each
    distance between two marks is drawn below the ruler, shortest first, to
    show that they're all different."""
    cert = witness(constant_id, "upper")
    if cert is None or n < 2:
        return None
    marks = sorted(read_marks(read_witness_data(cert)))
    pairs = sorted(itertools.combinations(marks, 2), key=lambda p: p[1] - p[0])
    check(len({b - a for a, b in pairs}) == len(pairs), f"{constant_id}: distances repeat")
    length = marks[-1] - marks[0]
    if exact_value(constant_id) is not None:
        check(length == exact_value(constant_id), f"{constant_id}: ruler isn't optimal")
    rows = pairs if n <= 6 else []
    u = length / (10 if rows else 16)  # height of the ruler, in the ruler's units
    depth = 0.7 * u * len(rows)
    label = 0.6 * u if rows else 0
    svg = Svg(-u, -depth - 0.4 * u, length + (1.6 if rows else 1) * u, u + 1.4 * label + 0.2 * u, size=max(SIZE, min(600, 40 * n)))
    svg.add(svg.rect(marks[0], 0, length, u, fill=FILL, stroke=INK, stroke_width=1))
    svg.add(svg.group((svg.line((a, 0), (a, u)) for a in marks), stroke=INK, stroke_width=2))
    if label:
        svg.add(svg.group((svg.text((a, u + 0.75 * label), a, label) for a in marks), fill=INK, font_family=FONT))
    for i, (a, b) in enumerate(rows):
        y = -0.7 * u * (i + 1)
        svg.add(svg.line((a, y), (b, y), stroke=EDGE, stroke_width=2),
                svg.group((svg.circle((x, y), 0.1 * u) for x in (a, b)), fill=EDGE),
                svg.text((b + 0.8 * u, y), b - a, 0.55 * u, fill=INK, font_family=FONT))
    return svg


####################
# Sorting networks #
####################

def render_sorting_network(constant_id: str, n: int, metric: str) -> Svg | None:
    """The smallest (or shallowest) known sorting network on n inputs, in
    Knuth's notation: wires run left to right, with the smallest value ending
    on the top one, and each comparator joins two wires. Comparators that act
    at the same step are drawn close together, in as few columns as don't
    overlap, and steps are spaced apart."""
    cert = witness(constant_id, "upper")
    if cert is None or n < 2:
        return None
    comparators = [(min(i, j), max(i, j)) for i, j in read_comparators(read_witness_data(cert))]
    measure = len(comparators) if metric == "size" else network_depth(comparators)
    check(measure <= cert["value"], f"{constant_id}: network exceeds its bound")
    if exact_value(constant_id) is not None:
        check(measure == exact_value(constant_id), f"{constant_id}: network isn't optimal")
    # Group comparators by step, then pack each step's into columns
    step: dict[int, int] = {}
    steps: list[list[tuple[int, int]]] = []
    for i, j in comparators:
        s = max(step.get(i, 0), step.get(j, 0)) + 1
        step[i] = step[j] = s
        if s > len(steps):
            steps.append([])
        steps[s - 1].append((i, j))
    xs: list[tuple[float, tuple[int, int]]] = []
    x = 0.0
    for layer in steps:
        columns: list[list[tuple[int, int]]] = []
        for i, j in sorted(layer, key=lambda c: (c[1] - c[0], c[0])):
            for column in columns:
                if all(j < a or i > b for a, b in column):
                    column.append((i, j))
                    break
            else:
                columns.append([(i, j)])
        for column in columns:
            xs.extend((x, c) for c in column)
            x += 0.45
        x += 0.55
    length = x - 0.55 + 0.45
    y = lambda wire: n - 1 - wire
    svg = Svg(-0.5, -0.5, length + 0.05, n - 0.5, size=max(SIZE, min(640, 20 * length)))
    svg.add(svg.group((svg.line((-0.5, y(k)), (length + 0.05, y(k))) for k in range(n)), stroke=INK, stroke_width=1))
    svg.add(svg.group((svg.line((cx, y(i)), (cx, y(j))) for cx, (i, j) in xs), stroke=EDGE, stroke_width=2))
    r = min(0.16, 0.08 * max(1.0, length / n))
    svg.add(svg.group((svg.circle((cx, y(w)), r) for cx, c in xs for w in c), fill=EDGE))
    return svg


##############
# Hypercubes #
##############

# Projections of Q_n to the plane, as the image of each unit vector: a small
# cube for the first three coordinates, offset along longer vectors for the
# others, chosen by a random search so that no vertex is close to an edge it
# isn't on.
HYPERCUBE_PROJECTIONS = {
    2: [(1, 0), (0, 1)],
    3: [(1, 0), (0, 1), (0.42, 0.3)],
    4: [(1, 0), (0, 1), (0.42, 0.3), (-0.43, 1.79)],
    5: [(1, 0), (0, 1), (0.42, 0.3), (-0.47, 1.97), (1.93, 0.65)],
}


def render_snake(constant_id: str, n: int, coil: bool) -> Svg | None:
    """The longest known snake (or coil) in Q_n, drawn over a projection of
    the hypercube."""
    cert = witness(constant_id, "lower")
    if cert is None or n < 2 or n not in HYPERCUBE_PROJECTIONS:
        return None
    transitions = read_transitions(read_witness_data(cert), n)
    check(is_snake(transitions, n, coil), f"{constant_id}: not an induced {'cycle' if coil else 'path'}")
    if exact_value(constant_id) is not None:
        check(len(transitions) == exact_value(constant_id), f"{constant_id}: witness isn't optimal")
    vectors = HYPERCUBE_PROJECTIONS[n]
    pos = [(sum(vectors[i][0] for i in range(n) if v >> i & 1), sum(vectors[i][1] for i in range(n) if v >> i & 1))
           for v in range(1 << n)]
    xs, ys = [p[0] for p in pos], [p[1] for p in pos]
    m = 0.15
    svg = Svg(min(xs) - m, min(ys) - m, max(xs) + m, max(ys) + m, size=SIZE if n <= 4 else 400)
    px = 1 / svg.scale  # one pixel, in drawing units
    svg.add(svg.group((svg.line(pos[v], pos[v ^ 1 << i]) for v in range(1 << n) for i in range(n) if not v >> i & 1),
                      stroke=MUTED, stroke_width=1.25 if n <= 4 else 1))
    vertices = transition_vertices(transitions)
    path = [pos[v] for v in vertices]
    style = dict(fill="none", stroke=EDGE, stroke_width=4 if n <= 4 else 3, stroke_linecap="round", stroke_linejoin="round")
    svg.add(svg.polygon(path[:-1], **style) if coil else svg.polyline(path, **style))
    on_path = set(vertices)
    radius = (3 if n <= 4 else 2) * px
    svg.add(svg.group((svg.circle(pos[v], radius) for v in range(1 << n) if v not in on_path), fill="#adb5bd"))
    svg.add(svg.group((svg.circle(pos[v], radius * 1.4) for v in on_path), fill=INK, stroke="white", stroke_width=1))
    if not coil:
        svg.add(svg.group((svg.circle(path[i], radius * 2) for i in (0, -1)), fill=PALETTE[1], stroke="white", stroke_width=1))
    return svg


def stamp_foldings(n: int) -> list[tuple[int, ...]]:
    """All foldings of a strip of n stamps, as the position of each stamp in
    the folded stack. The crease after stamp i is on the right for even i and
    the left for odd i, and creases on the same side can't cross."""
    foldings = []
    for pos in itertools.permutations(range(n)):
        ok = True
        for side in (0, 1):
            creases = [sorted((pos[i], pos[i + 1])) for i in range(side, n - 1, 2)]
            if any(a < c < b < d or c < a < d < b for (a, b), (c, d) in itertools.combinations(creases, 2)):
                ok = False
                break
        if ok:
            foldings.append(pos)
    return foldings


def draw_folding(svg: Svg, pos: Sequence[int], x0: float, y0: float, label: bool) -> list[str]:
    """The folded strip as one path, stamps 2 units long and stacked 1 apart,
    with its bottom left at (x0, y0)."""
    n = len(pos)
    elements = []
    d = ""
    for i in range(n):
        y = y0 + pos[i]
        left, right = (x0, x0 + 2) if i % 2 == 0 else (x0 + 2, x0)
        if i == 0:
            d += f"M{num(svg.x(left))} {num(svg.y(y))}"
        else:
            # Arc from the end of the previous stamp, bulging outward
            r = abs(y - (y0 + pos[i - 1])) / 2 * svg.scale
            going_up = y > y0 + pos[i - 1]
            sweep = int(not going_up) if i % 2 == 1 else int(going_up)
            d += f"A{num(r)} {num(r)} 0 0 {sweep} {num(svg.x(left))} {num(svg.y(y))}"
        d += f"L{num(svg.x(right))} {num(svg.y(y))}"
        if label:
            elements.append(svg.text((x0 + 1, y + 0.32), i + 1, 0.42))
    return [svg.path(d, fill="none", stroke=EDGE, stroke_width=3, stroke_linecap="round", stroke_linejoin="round"),
            svg.group(elements, fill=INK, font_family=FONT)]


def render_stamp_folding(constant_id: str, n: int) -> Svg | None:
    """All foldings of n stamps for small n, or one of them."""
    if n > 8:
        return None
    foldings = stamp_foldings(n)
    check(len(foldings) == exact_value(constant_id), f"{constant_id}: {len(foldings)} foldings")
    if n > 4:
        foldings = [foldings[len(foldings) // 2]]
    cols = math.ceil(math.sqrt(len(foldings)))
    rows = math.ceil(len(foldings) / cols)
    margin = (n - 1) / 2 + 0.6  # room for arcs on either side
    cell_w, cell_h = 2 + 2 * margin, n + 0.2
    w, h = cols * cell_w, rows * cell_h
    svg = Svg(0, 0, w, h, size=min(SIZE, 40 * max(w, h)))  # at most 40 px per unit, so few stamps aren't huge
    for k, pos in enumerate(foldings):
        x0 = (k % cols) * cell_w + margin
        y0 = (rows - 1 - k // cols) * cell_h + 0.4
        svg.add(*draw_folding(svg, pos, x0, y0, label=len(foldings) == 1 or n <= 3))
    return svg


def map_foldings(m: int, n: int) -> list[tuple[int, ...]]:
    """All foldings of an m × n map into a unit square, as the position of
    each cell (row by row) in the folded stack. As for stamps, the creases
    between columns c and c + 1 fall on one side of the square or the other
    by the parity of c, and likewise for rows, and creases on the same side
    can't cross."""
    cell = lambda r, c: r * n + c
    sides: dict[tuple[str, int], list[tuple[int, int]]] = {}
    for r in range(m):
        for c in range(n - 1):
            sides.setdefault(("column", c % 2), []).append((cell(r, c), cell(r, c + 1)))
    for r in range(m - 1):
        for c in range(n):
            sides.setdefault(("row", r % 2), []).append((cell(r, c), cell(r + 1, c)))
    foldings = []
    for pos in itertools.permutations(range(m * n)):
        if all(not (a < c < b < d or c < a < d < b)
               for creases in sides.values()
               for (a, b), (c, d) in itertools.combinations([sorted((pos[u], pos[v])) for u, v in creases], 2)):
            foldings.append(pos)
    return foldings


def render_map_folding(constant_id: str, m: int, n: int) -> Svg | None:
    """All foldings of a small map, each drawn as the map with its cells
    numbered and shaded by their place in the folded stack, 1 on top."""
    if m * n > 4:
        return None
    foldings = map_foldings(m, n)
    check(len(foldings) == exact_value(constant_id), f"{constant_id}: {len(foldings)} foldings")
    cols = math.ceil(math.sqrt(2 * len(foldings)))
    rows = math.ceil(len(foldings) / cols)
    gap = 0.7
    w, h = cols * (n + gap) - gap, rows * (m + gap) - gap
    svg = Svg(0, 0, w, h)
    shades = ["#3a6ea5", "#6f93bd", "#a3b9d4", "#dbe7f5"]  # top of the stack to the bottom
    cells, labels = [], []
    for k, pos in enumerate(foldings):
        x0 = (k % cols) * (n + gap)
        y0 = (rows - 1 - k // cols) * (m + gap)
        for r in range(m):
            for c in range(n):
                height = m * n - 1 - pos[r * n + c]  # 0 on top
                x, y = x0 + c, y0 + m - 1 - r
                cells.append(svg.rect(x, y, 1, 1, fill=shades[height * (len(shades) - 1) // max(1, m * n - 1)]))
                labels.append(svg.text((x + 0.5, y + 0.5), height + 1, 0.45,
                                       fill="white" if height < (m * n) / 2 else INK))
    svg.add(svg.group(cells, stroke="white", stroke_width=2))
    svg.add(svg.group(labels, font_family=FONT, font_weight="bold"))
    return svg


###################
# Turing machines #
###################

# Champion machines in standard text format: for each state, the actions on
# reading 0 and 1 (write, move, next state; Z halts)
BUSY_BEAVERS = {
    "shift": {1: "1RZ---", 2: "1RB1LB_1LA1RZ", 3: "1RB1RZ_1LB0RC_1LC1LA", 4: "1RB1LB_1LA0LC_1RZ1LD_1RD0RA",
              5: "1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA"},
    "ones": {1: "1RZ---", 2: "1RB1LB_1LA1RZ", 3: "1RB1RZ_0RC1RB_1LC1LA", 4: "1RB1LB_1LA0LC_1RZ1LD_1RD0RA",
             5: "1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA"},
}


def run_machine(machine: str, limit: int = 10_000) -> list[tuple[dict[int, int], int, int]]:
    """Run a machine on a blank tape: the tape, head and state before each
    step, and after the last (state -1 when halted)."""
    rules = [machine[i:i + 6] for i in range(0, len(machine), 7)]
    tape: dict[int, int] = {}
    head, state = 0, 0
    history = []
    for _ in range(limit):
        history.append((dict(tape), head, state))
        if state < 0:
            return history
        action = rules[state][3 * tape.get(head, 0):][:3]
        tape[head] = int(action[0])
        head += 1 if action[1] == "R" else -1
        state = -1 if action[2] == "Z" else ord(action[2]) - ord("A")
    raise ValueError(f"{machine} didn't halt in {limit} steps")


@functools.cache
def sample_machine(machine: str, frames: int, tape_size: int = 1 << 16) -> tuple[int, int, int, int, int, list[bytes]]:
    """Run a machine too long to record every step, keeping between `frames`
    and twice that many snapshots of the tape, evenly spaced in time. Returns
    the steps, the 1s left, the leftmost and rightmost cells visited, the
    head at the halt, and the snapshots (the last at the halt)."""
    actions = []
    for rule in machine.split("_"):
        for symbol in (0, 1):
            write, move, state = rule[3 * symbol:3 * symbol + 3]
            actions.append((int(write), 1 if move == "R" else -1, -1 if state == "Z" else ord(state) - ord("A")))
    tape = bytearray(tape_size)
    head = lo = hi = tape_size // 2
    state, steps, every = 0, 0, 1
    snapshots = [bytes(tape)]
    while state >= 0:
        for _ in range(every):
            write, move, state = actions[2 * state + tape[head]]
            tape[head] = write
            head += move
            steps += 1
            if head < lo:
                lo = head
            elif head > hi:
                hi = head
            if state < 0:
                break
        check(0 < lo and hi < tape_size - 1, f"{machine} ran off a tape of {tape_size} cells")
        snapshots.append(bytes(tape))
        if len(snapshots) > 2 * frames and state >= 0:
            snapshots = snapshots[::2]
            every *= 2
    return steps, tape.count(1), lo, hi, head, snapshots


def rule_table(svg: Svg, machine: str, x0: float, y0: float, px: float) -> list[str]:
    """A machine's rules as a table with its top left at (x0, y0): a row per
    state and a column per symbol read, each entry the symbol written, the
    move and the next state (H to halt). `px` is the size of a pixel in
    drawing units."""
    rules = machine.split("_")
    row, label_w, action_w = 24 * px, 26 * px, 40 * px
    # A dy shift, not dominant-baseline: Safari doesn't pass dominant-baseline
    # on to a <tspan>, so the colored next state would sit on its own baseline.
    font = dict(font_size=13, text_anchor="middle", dy="0.35em")
    elements = []
    for j in range(2):
        elements.append(svg.text((x0 + label_w + (j + 0.5) * action_w, y0 - row / 2), j, 13 * px, fill="#6c757d"))
    for i, rule in enumerate(rules):
        y = y0 - (i + 1.5) * row
        elements.append(svg.line((x0, y + row / 2), (x0 + label_w + 2 * action_w, y + row / 2), stroke=MUTED, stroke_width=1))
        elements.append(svg.circle((x0 + label_w / 2, y), 9 * px, fill=PALETTE[i]))
        elements.append(svg.text((x0 + label_w / 2, y), chr(ord("A") + i), 12 * px, fill="white", font_weight="bold"))
        for j in range(2):
            action = rule[3 * j:3 * j + 3]
            x = svg.x(x0 + label_w + (j + 0.5) * action_w)
            if action == "---":
                elements.append(f"<text{attrs(x=x, y=svg.y(y), fill=MUTED, **font)}>–</text>")
                continue
            arrow = "→" if action[1] == "R" else "←"
            halt = action[2] == "Z"
            color = INK if halt else PALETTE[ord(action[2]) - ord("A")]
            elements.append(f"<text{attrs(x=x, y=svg.y(y), fill=INK, **font)}>{action[0]}{arrow}"
                            f"<tspan{attrs(fill=color, font_weight='bold')}>{'H' if halt else action[2]}</tspan></text>")
    return [svg.group(elements, font_family=FONT)]


def render_busy_beaver(constant_id: str, kind: str, n: int) -> Svg | None:
    """A champion machine's rule table, and its space-time diagram: time runs
    left to right and the tape top to bottom, with cells holding 1 shaded and
    the head at each step marked in its state's color (white once halted)."""
    machine = BUSY_BEAVERS[kind].get(n)
    if machine is None:
        return None
    if n >= 5:
        return render_long_busy_beaver(constant_id, kind, n, machine)
    history = run_machine(machine)
    steps = len(history) - 1
    ones = sum(history[-1][0].values())
    check((steps if kind == "shift" else ones) == exact_value(constant_id), f"{constant_id}: {steps} steps, {ones} ones")
    cells = sorted({p for tape, head, _ in history for p in [*tape, head]})
    lo, hi = cells[0], cells[-1]
    height = hi - lo + 1
    # Narrow the time steps of long runs so the diagram isn't too wide
    dt = max(0.4, min(1, 3 * height / len(history)))
    width = len(history) * dt
    # Size the diagram in pixels per tape cell, and the table in pixels
    px = 1 / min(24, 520 / max(width, height))
    table_w, table_h, gap = 106 * px, (n + 1) * 24 * px, 20 * px
    total_h = max(height, table_h)
    xmin = -(table_w + gap)
    svg = Svg(xmin, 0, width, total_h, size=max(width - xmin, total_h) / px)
    oy = (total_h - height) / 2  # bottom of the diagram
    svg.add(*rule_table(svg, machine, xmin, (total_h + table_h) / 2, px))
    svg.add(svg.rect(0, oy, width, height, fill="#f1f3f5"))
    # Each cell's 1s, merged over consecutive steps
    ones_cells = []
    for p in range(lo, hi + 1):
        bits = [tape.get(p, 0) for tape, _, _ in history] + [0]
        start = None
        for t, bit in enumerate(bits):
            if bit and start is None:
                start = t
            elif not bit and start is not None:
                ones_cells.append(svg.rect(start * dt, oy + hi - p + 0.06, (t - start) * dt, 0.88))
                start = None
    svg.add(svg.group(ones_cells, fill="#9fb4cc"))
    heads: dict[int, list[str]] = {s: [] for s in range(-1, n)}
    for t, (_, head, state) in enumerate(history):
        heads[state].append(svg.circle(((t + 0.5) * dt, oy + hi - head + 0.5), min(0.3, 0.45 * dt)))
    for state, marks in heads.items():
        if marks:
            svg.add(svg.group(marks, fill=PALETTE[state] if state >= 0 else "white", stroke=INK if state < 0 else None,
                              stroke_width=0.75 if state < 0 else None))
    return svg


def mix(color1: str, color2: str, t: float) -> str:
    """The color a fraction t of the way from color1 to color2."""
    c1, c2 = (int(color1[i:i + 2], 16) for i in (1, 3, 5)), (int(color2[i:i + 2], 16) for i in (1, 3, 5))
    return "#" + "".join(f"{round(a + (b - a) * t):02x}" for a, b in zip(c1, c2))


def render_long_busy_beaver(constant_id: str, kind: str, n: int, machine: str) -> Svg:
    """For a machine that runs too long to show each step: the rule table and
    a coarse space-time diagram, each block shaded by the share of its cells
    holding 1 in a snapshot of the tape, with the head marked at the halt."""
    columns, rows, levels = 240, 120, 4
    steps, ones, lo, hi, head, snapshots = sample_machine(machine, columns)
    check((steps if kind == "shift" else ones) == exact_value(constant_id), f"{constant_id}: {steps} steps, {ones} ones")
    frames = [snapshots[round(i * (len(snapshots) - 1) / (columns - 1))] for i in range(columns)]
    edges = [lo + round(r * (hi + 1 - lo) / rows) for r in range(rows + 1)]  # tape cells in each row, left to right
    px = 1 / min(24, 520 / columns)
    table_w, table_h, gap = 106 * px, (n + 1) * 24 * px, 20 * px
    total_h = max(rows, table_h)
    xmin = -(table_w + gap)
    svg = Svg(xmin, 0, columns, total_h, size=max(columns - xmin, total_h) / px)
    oy = (total_h - rows) / 2  # bottom of the diagram
    svg.add(*rule_table(svg, machine, xmin, (total_h + table_h) / 2, px))
    svg.add(svg.rect(0, oy, columns, rows, fill="#f1f3f5"))
    # Blocks shaded by level, merged down each column, with the tape's left
    # end at the top as in the diagrams of smaller machines
    blocks: dict[int, list[str]] = {level: [] for level in range(1, levels + 1)}
    for c, frame in enumerate(frames):
        shades = [math.ceil(levels * frame.count(1, edges[r], edges[r + 1]) / (edges[r + 1] - edges[r])) for r in range(rows)]
        start = 0
        for r in range(1, rows + 1):
            if r == rows or shades[r] != shades[start]:
                if shades[start]:
                    blocks[shades[start]].append(svg.rect(c, oy + rows - r, 1, r - start))
                start = r
    for level, rects in blocks.items():
        svg.add(svg.group(rects, fill=mix("#f1f3f5", "#7f9cbf", level / levels), shape_rendering="crispEdges"))
    head_row = next(r for r in range(rows) if edges[r] <= head < edges[r + 1])
    svg.add(svg.circle((columns - 0.5, oy + rows - head_row - 0.5), 2.2, fill="white", stroke=INK, stroke_width=0.75))
    return svg


############
# Cap sets #
############

def render_cap_set(constant_id: str, n: int) -> Svg | None:
    """The largest known cap set in F_3^n, drawn as in the card game SET: the
    points of F_3^n are cells of a grid, nested 3 by 3 blocks, with even
    coordinates across and odd coordinates up, from the innermost blocks out.
    Gaps between blocks widen with their level, so lines show as rows,
    columns and diagonals of blocks."""
    cert = witness(constant_id, "lower")
    if cert is None or n > 6:
        return None
    points = read_ternary_points(read_witness_data(cert), n)
    check(is_cap(points), f"{constant_id}: three points are on a line")
    if exact_value(constant_id) is not None:
        check(len(points) == exact_value(constant_id), f"{constant_id}: witness isn't optimal")
    gap = [0.0, 0.35, 0.8, 1.6]  # between blocks at each level, in cells

    def coord(digits: Sequence[int]) -> float:
        x, size = 0.0, 1.0  # size of a block at this level, with its gaps
        for level, d in enumerate(digits):
            x += d * (size + gap[level + 1])
            size = 3 * size + 2 * gap[level + 1]
        return x

    cols, rows = (n + 1) // 2, n // 2
    width = coord([2] * cols) + 1
    height = coord([2] * rows) + 1 if rows else 1
    svg = Svg(0, 0, width, height, size=SIZE if n <= 4 else 400)
    cap = set(points)
    cells, dots = [], []
    for p in itertools.product(range(3), repeat=n):
        x, y = coord(p[0::2]), coord(p[1::2])
        cells.append(svg.rect(x + 0.06, y + 0.06, 0.88, 0.88))
        if p in cap:
            dots.append(svg.circle((x + 0.5, y + 0.5), 0.36))
    svg.add(svg.group(cells, fill=MUTED, rx=1.5 if n >= 5 else 3))
    svg.add(svg.group(dots, fill=EDGE))
    return svg


####################
# No-three-in-line #
####################

def render_no_three_in_line(constant_id: str, n: int) -> Svg | None:
    """The points of a no-three-in-line configuration, drawn on the n x n
    grid."""
    cert = witness(constant_id, "lower")
    if cert is None or n < 2:
        return None
    points = read_grid_points(read_witness_data(cert))
    check(no_three_collinear(points), f"{constant_id}: three points are on a line")
    if exact_value(constant_id) is not None:
        check(len(points) == exact_value(constant_id), f"{constant_id}: witness isn't optimal")
    m = 0.5
    svg = Svg(-m, -m, n - 1 + m, n - 1 + m, size=SIZE if n <= 30 else 400)
    if n <= 30:  # grid lines, or for larger grids just its square, since lines would crowd out the points
        grid = [svg.line((i, 0), (i, n - 1)) for i in range(n)] + [svg.line((0, i), (n - 1, i)) for i in range(n)]
        svg.add(svg.group(grid, stroke=MUTED, stroke_width=1))
        radius = 0.32
    else:
        svg.add(svg.rect(-m, -m, n, n, fill="#f1f3f5", stroke=MUTED, stroke_width=1))
        radius = 0.5
    svg.add(svg.group((svg.circle((y, n - 1 - x), radius) for x, y in points), fill=EDGE))
    return svg


##################
# Isosceles sets #
##################

def render_isosceles_set(constant_id: str, n: int) -> Svg | None:
    """An isosceles set in the line, plane or space, with each segment between
    two points colored by its length."""
    cert = witness(constant_id, "lower")
    if cert is None or n > 3:
        return None
    exact = read_radical_points(read_witness_data(cert))
    check(is_isosceles_set(exact) and affine_dimension(exact) <= n, f"{constant_id}: not an isosceles set in R^{n}")
    if exact_value(constant_id) is not None:
        check(len(exact) == exact_value(constant_id), f"{constant_id}: witness isn't optimal")
    # Coordinates in an orthonormal basis of the points' affine span
    pts = [[float(c) for c in p] for p in exact]
    diffs = [[a - b for a, b in zip(p, pts[0])] for p in pts]
    basis: list[list[float]] = []
    for d in diffs:
        v = d[:]
        for b in basis:
            dot = sum(x * y for x, y in zip(v, b))
            v = [x - dot * y for x, y in zip(v, b)]
        norm = math.sqrt(sum(x * x for x in v))
        if norm > 1e-9:
            basis.append([x / norm for x in v])
    local = [[sum(x * y for x, y in zip(d, b)) for b in basis] + [0.0] * (3 - len(basis)) for d in diffs]
    if n == 1:
        flat = [(c[0], 0.0) for c in local]
    elif n == 2:
        flat = [(c[0], c[1]) for c in local]
    else:
        # Put the line through the two points farthest apart (the axis of Kelly's set) upright, then tilt
        i, k = max(itertools.combinations(range(len(local)), 2), key=lambda e: math.dist(local[e[0]], local[e[1]]))
        up = [a - b for a, b in zip(local[k], local[i])]
        norm = math.sqrt(sum(x * x for x in up))
        up = [x / norm for x in up]
        e1 = next(v for v in ([1.0, 0, 0], [0, 1.0, 0]) if abs(sum(a * b for a, b in zip(v, up))) < 0.9)
        dot = sum(a * b for a, b in zip(e1, up))
        e1 = [a - dot * b for a, b in zip(e1, up)]
        norm = math.sqrt(sum(x * x for x in e1))
        e1 = [x / norm for x in e1]
        e2 = [up[1] * e1[2] - up[2] * e1[1], up[2] * e1[0] - up[0] * e1[2], up[0] * e1[1] - up[1] * e1[0]]
        flat = []
        for c in local:
            x, y, z = (sum(a * b for a, b in zip(c, e)) for e in (e1, e2, up))
            flat.append((x + 0.35 * y, z + 0.3 * y))
    xs, ys = [p[0] for p in flat], [p[1] for p in flat]
    span = max(max(xs) - min(xs), max(ys) - min(ys))
    m = 0.08 * span
    svg = Svg(min(xs) - m, min(ys) - m, max(xs) + m, max(ys) + m)
    squared = [[sum(((a - b) * (a - b) for a, b in zip(p, q)), Radical()) for q in exact] for p in exact]
    lengths = sorted({squared[i][j] for i in range(len(exact)) for j in range(i + 1, len(exact))}, key=float)
    segments = sorted(((i, j) for i in range(len(exact)) for j in range(i + 1, len(exact))),
                      key=lambda e: -float(squared[e[0]][e[1]]))
    for i, j in segments:
        color = PALETTE[lengths.index(squared[i][j]) % len(PALETTE)]
        svg.add(svg.line(flat[i], flat[j], stroke=color, stroke_width=2.5 if n == 1 else 1.75, stroke_opacity=0.85))
    svg.add(svg.group((svg.circle(p, 5 / svg.scale) for p in flat), fill=INK, stroke="white", stroke_width=1.5))
    return svg


################################
# Rectilinear crossing numbers #
################################

def render_rectilinear_crossing(constant_id: str, n: int) -> Svg | None:
    """A straight-line drawing of K_n with the fewest crossings known, with
    the crossings marked. Drawn only for small n, where the points aren't
    packed too tightly to see."""
    cert = witness(constant_id, "upper")
    if cert is None or n > 12:
        return None
    points = read_integer_points(read_witness_data(cert))
    check(len(points) == n and no_three_collinear(points), f"{constant_id}: not {n} points in general position")
    crossings = rectilinear_crossings(points)
    check(crossings <= cert["value"], f"{constant_id}: witness has {crossings} crossings")
    if exact_value(constant_id) is not None:
        check(crossings == exact_value(constant_id), f"{constant_id}: witness isn't optimal")
    xs, ys = [p[0] for p in points], [p[1] for p in points]
    span = max(max(xs) - min(xs), max(ys) - min(ys))
    m = 0.05 * span
    svg = Svg(min(xs) - m, min(ys) - m, max(xs) + m, max(ys) + m)
    edges = list(itertools.combinations(range(n), 2))
    svg.add(svg.group((svg.line(points[i], points[j]) for i, j in edges), stroke=EDGE, stroke_width=1.25, stroke_opacity=0.8))
    marks = []
    for (a, b), (c, d) in itertools.combinations(edges, 2):
        if len({a, b, c, d}) < 4:
            continue
        p, q, r, s = points[a], points[b], points[c], points[d]
        if orientation(p, q, r) * orientation(p, q, s) < 0 and orientation(r, s, p) * orientation(r, s, q) < 0:
            t = orientation(r, s, p) / (orientation(r, s, p) - orientation(r, s, q))
            marks.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
    check(len(marks) == crossings, f"{constant_id}: counted {len(marks)} crossings, not {crossings}")
    svg.add(svg.group((svg.circle(x, 2.5 / svg.scale) for x in marks), fill=PALETTE[1]))
    svg.add(svg.group((svg.circle(p, 4.5 / svg.scale) for p in points), fill=INK, stroke="white", stroke_width=1.5))
    return svg


#####################
# Line arrangements #
#####################

Line = tuple[int, int, int]  # (a, b, c) for the line ax + by = c

# Example arrangements, the lines in each with integer coefficients. For 5
# lines in general position these are all 6 kinds, found by random search
# and then nudged apart to spread out their intersections.
LINE_ARRANGEMENTS: dict[tuple[str, int], list[list[Line]]] = {
    ("general", 5): [
        [(11, 1, 30), (-9, -7, 28), (3, 11, 21), (4, -10, 36), (-9, 6, 19)],
        [(14, 7, 24), (-6, -15, -5), (-16, -1, -10), (-10, 12, 2), (5, -15, -18)],
        [(-13, -1, 24), (7, -11, 31), (-8, -10, 0), (1, -13, 34), (-12, 5, 17)],
        [(-3, -10, -34), (-6, -8, -6), (-5, 9, -30), (8, -6, -2), (10, 0, -15)],
        [(-6, -12, 4), (-13, 1, -37), (-8, 10, -29), (10, 8, -16), (-4, 12, -7)],
        [(0, -9, 8), (6, -7, 3), (9, -1, 6), (-8, -3, 17), (4, 8, 15)],
    ],
    ("any", 6): [
        [(2, 17, -13), (-6, 16, 35), (-17, -2, -13), (12, -12, -47), (-11, -13, -21), (17, -2, 32)],  # general position
        [(0, 1, 0), (1, 0, 0), (1, 1, 0), (1, -1, 0), (1, 3, 0), (3, -1, 0)],  # all through one point
        [(1, 0, -1), (1, 0, 0), (1, 0, 1), (0, 1, -1), (0, 1, 0), (0, 1, 1)],  # a grid
        [(0, 1, 1), (0, 1, -1), (2, -1, 1), (2, -1, -1), (2, 1, 0), (2, 1, 2)],  # three pairs of parallels
        [(0, 1, 1), (1, 1, 1), (1, -1, -1), (0, 1, -1), (1, 1, -1), (1, -1, 1)],  # three lines through each of two points
        [(1, 0, -1), (1, 0, 1), (1, 0, 3), (0, 1, 0), (1, 1, 0), (1, -1, 0)],  # three parallels and three concurrent
    ],
}


def arrangement_type(lines: Sequence[Line]) -> tuple:
    """A canonical form of a line arrangement's combinatorial type, the same
    for two arrangements just when one can be deformed into the other or its
    mirror image without lines passing through intersections or becoming
    parallel. It records the circular order of the lines' ends at infinity
    (parallel lines sharing an end) and the order of the intersections along
    each line, minimized over the ways to label the lines and orient them by
    a starting end and direction around infinity."""
    n = len(lines)
    for (a1, b1, c1), (a2, b2, c2) in itertools.combinations(lines, 2):
        check(a1 * b2 != a2 * b1 or a1 * c2 != a2 * c1 or b1 * c2 != b2 * c1, f"repeated line in {lines}")

    def same_direction(e: tuple[int, int], f: tuple[int, int]) -> bool:
        (i, s), (j, t) = e, f
        (a1, b1, _), (a2, b2, _) = lines[i], lines[j]
        return a1 * b2 == a2 * b1 and s * t * (a1 * a2 + b1 * b2) > 0

    # Each line's two ends, along (b, -a) for s = 1 and the reverse for s = -1,
    # grouped by direction in counterclockwise order
    ends = sorted(((i, s) for i in range(n) for s in (1, -1)),
                  key=lambda e: math.atan2(-lines[e[0]][0] * e[1], lines[e[0]][1] * e[1]) % (2 * math.pi))
    groups: list[list[tuple[int, int]]] = []
    for e in ends:
        if groups and same_direction(groups[-1][0], e):
            groups[-1].append(e)
        else:
            groups.append([e])
    if len(groups) > 1 and same_direction(groups[0][0], groups[-1][0]):
        groups[0] = groups.pop() + groups[0]
    # The lines through each intersection point, and the points along each line
    points: dict[tuple[Fraction, Fraction], set[int]] = {}
    for i, j in itertools.combinations(range(n), 2):
        (a1, b1, c1), (a2, b2, c2) = lines[i], lines[j]
        det = a1 * b2 - a2 * b1
        if det:
            points.setdefault((Fraction(c1 * b2 - c2 * b1, det), Fraction(a1 * c2 - a2 * c1, det)), set()).update((i, j))
    along = [[frozenset(on) for p, on in sorted(points.items(), key=lambda t: t[0][0] * b - t[0][1] * a) if i in on]
             for i, (a, b, _) in enumerate(lines)]
    best = None
    for start, step in itertools.product(range(len(groups)), (1, -1)):
        order = [groups[(start + step * t) % len(groups)] for t in range(len(groups))]
        first: dict[int, int] = {}  # the end each line is first met at
        for group in order:
            for i, s in group:
                first.setdefault(i, s)
        ties = [[i for i, s in group if first[i] == s] for group in order]
        for perms in itertools.product(*(itertools.permutations(t) for t in ties if t)):
            label = {i: k for k, i in enumerate(i for perm in perms for i in perm)}
            ends_form = tuple(tuple(sorted(label[i] for i, _ in group)) for group in order)
            local: list[tuple] = [()] * n
            for i in range(n):  # the points along each line, from the end it's first met at
                pts = along[i] if first[i] == -1 else along[i][::-1]
                local[label[i]] = tuple(tuple(sorted(label[j] for j in on if j != i)) for on in pts)
            form = (ends_form, tuple(local))
            if best is None or form < best:
                best = form
    return best


def in_general_position(lines: Sequence[Line]) -> bool:
    ends, local = arrangement_type(lines)
    return len(ends) == 2 * len(lines) and all(len(on) == 1 for pts in local for on in pts)


def draw_arrangement(svg: Svg, lines: Sequence[Line], cx: float, cy: float, r: float) -> list[str]:
    """An arrangement drawn in the disk of radius r about (cx, cy), scaled so
    its intersections fill the middle of the disk."""
    unit = [(a / math.hypot(a, b), b / math.hypot(a, b), c / math.hypot(a, b)) for a, b, c in lines]
    pts = [((c1 * b2 - c2 * b1) / (a1 * b2 - a2 * b1), (a1 * c2 - a2 * c1) / (a1 * b2 - a2 * b1))
           for (a1, b1, c1), (a2, b2, c2) in itertools.combinations(unit, 2) if abs(a1 * b2 - a2 * b1) > 1e-9]
    if pts:
        mx = (min(x for x, _ in pts) + max(x for x, _ in pts)) / 2
        my = (min(y for _, y in pts) + max(y for _, y in pts)) / 2
    else:  # all parallel
        mx = my = 0
    extent = max([math.dist(p, (mx, my)) for p in pts] + [abs(a * mx + b * my - c) for a, b, c in unit])
    scale = 0.78 * r / extent if extent else r
    segments = []
    for a, b, c in unit:
        # The line's closest point to the center, then out along it to the circle
        d = (c - a * mx - b * my) * scale
        half = math.sqrt(max(r * r - d * d, 0))
        px, py = cx + a * d, cy + b * d
        segments.append(svg.line((px - b * half, py + a * half), (px + b * half, py - a * half)))
    dots = {(round(x, 9), round(y, 9)) for x, y in pts}
    return [svg.circle((cx, cy), r, fill="#f1f3f5"),
            svg.group(segments, stroke=EDGE, stroke_width=1.5, stroke_linecap="round"),
            svg.group((svg.circle((cx + (x - mx) * scale, cy + (y - my) * scale), 2.5 / svg.scale) for x, y in dots), fill=INK)]


def render_line_arrangements(constant_id: str, n: int, general: bool) -> Svg | None:
    """Arrangements of n lines, each in a disk: all of them when there are
    few, or a sample of different kinds."""
    examples = LINE_ARRANGEMENTS.get(("general" if general else "any", n))
    if examples is None:
        return None
    types = set()
    for lines in examples:
        check(len(lines) == n, f"{constant_id}: {lines} isn't {n} lines")
        check(in_general_position(lines) or not general, f"{constant_id}: {lines} isn't in general position")
        types.add(arrangement_type(lines))
    check(len(types) == len(examples), f"{constant_id}: arrangements repeat")
    if general:
        check(len(examples) == exact_value(constant_id), f"{constant_id}: {len(examples)} arrangements")
    cols = 3
    rows = math.ceil(len(examples) / cols)
    gap = 0.15
    svg = Svg(0, 0, cols * (2 + gap) - gap, rows * (2 + gap) - gap)
    for k, lines in enumerate(examples):
        svg.add(*draw_arrangement(svg, lines, 1 + (k % cols) * (2 + gap), 1 + (rows - 1 - k // cols) * (2 + gap), 1))
    return svg


#######################################
# Chromatic number of Euclidean space #
#######################################

HEX_R = 0.45  # circumradius of the hexagons in Isbell's coloring, so diameter 0.9 < 1
SEVEN = PALETTE + ["#7e6bb0"]  # seven colors for the hexagons


def hex_center(q: int, s: int) -> tuple[float, float]:
    """The center of the pointy-top hexagon at axial coordinates (q, s)."""
    return (HEX_R * math.sqrt(3) * (q + s / 2), HEX_R * 1.5 * s)


def hex_corners(q: int, s: int) -> list[tuple[float, float]]:
    cx, cy = hex_center(q, s)
    return [(cx + HEX_R * math.cos(math.radians(90 + 60 * k)), cy + HEX_R * math.sin(math.radians(90 + 60 * k))) for k in range(6)]


def hex_color(q: int, s: int) -> int:
    """The color of a hexagon: the same-colored ones form the sublattice
    spanned by (1, 2) and (-3, 1), centers sqrt(21) circumradii apart."""
    return (q + 3 * s) % 7


def hex_at(p: Sequence[float]) -> tuple[int, int]:
    """The hexagon containing a point (by cube rounding)."""
    fq = (math.sqrt(3) / 3 * p[0] - p[1] / 3) / HEX_R
    fs = (2 / 3 * p[1]) / HEX_R
    fz = -fq - fs
    q, s, z = round(fq), round(fs), round(fz)
    dq, ds, dz = abs(q - fq), abs(s - fs), abs(z - fz)
    if dq > ds and dq > dz:
        q = -s - z
    elif ds > dz:
        s = -q - z
    return q, s


def segment_distance(p: Sequence[float], a: Sequence[float], b: Sequence[float]) -> float:
    ax, ay, bx, by = a[0], a[1], b[0], b[1]
    t = max(0.0, min(1.0, ((p[0] - ax) * (bx - ax) + (p[1] - ay) * (by - ay)) / ((bx - ax) ** 2 + (by - ay) ** 2)))
    return math.dist(p, (ax + t * (bx - ax), ay + t * (by - ay)))


def polygon_distance(a: Sequence[Sequence[float]], b: Sequence[Sequence[float]]) -> float:
    """The distance between two disjoint convex polygons: the least distance
    from a vertex of one to an edge of the other."""
    return min(segment_distance(p, *edge)
               for poly, other in ((a, b), (b, a)) for p in poly
               for edge in zip(other, list(other[1:]) + [other[0]]))


def moser_spindle(angle: float = 0.0) -> tuple[list[tuple[float, float]], list[tuple[int, int]]]:
    """The Moser spindle: two rhombi of two unit equilateral triangles sharing
    a vertex, turned so that their far tips are a unit apart."""
    turn = 2 * math.asin(1 / (2 * math.sqrt(3)))
    pos = [(0.0, 0.0)]
    edges = []
    for k, phi in enumerate((angle, angle + turn)):
        b, c, d = 1 + 3 * k, 2 + 3 * k, 3 + 3 * k
        pos += [(math.cos(phi - math.pi / 6), math.sin(phi - math.pi / 6)),
                (math.cos(phi + math.pi / 6), math.sin(phi + math.pi / 6)),
                (math.sqrt(3) * math.cos(phi), math.sqrt(3) * math.sin(phi))]
        edges += [(0, b), (0, c), (b, c), (b, d), (c, d)]
    edges.append((3, 6))
    return pos, edges


def chromatic_number(n: int, edges: Sequence[tuple[int, int]]) -> int:
    """The chromatic number of a small graph, by brute force."""
    for k in itertools.count(1):
        if any(all(colors[i] != colors[j] for i, j in edges) for colors in itertools.product(range(k), repeat=n)):
            return k
    raise AssertionError


def render_chromatic_space(constant_id: str, n: int) -> Svg | None:
    """For the plane: Isbell's coloring by hexagons of diameter just under
    1 in seven colors, so no two points a unit apart share a color, with a
    Moser spindle laid on it, a unit-distance graph that needs four colors."""
    if n != 2:
        return None
    # Hexagons have diameter under 1, and same-colored ones are over 1 apart
    check(2 * HEX_R < 1, f"{constant_id}: hexagons too wide")
    same = [(q, s) for q in range(-4, 5) for s in range(-4, 5) if (q, s) != (0, 0) and hex_color(q, s) == hex_color(0, 0)]
    gap = min(polygon_distance(hex_corners(0, 0), hex_corners(q, s)) for q, s in same)
    check(gap > 1, f"{constant_id}: same-colored hexagons {gap:.3f} apart")
    pos, edges = moser_spindle(math.radians(-4))
    check(all(abs(math.dist(pos[i], pos[j]) - 1) < 1e-12 for i, j in edges), f"{constant_id}: spindle edges aren't unit")
    check(chromatic_number(len(pos), edges) == 4, f"{constant_id}: spindle isn't 4-chromatic")
    # Place the spindle in the middle of the drawing, away from hexagon edges
    xs, ys = [p[0] for p in pos], [p[1] for p in pos]
    shift = (-(min(xs) + max(xs)) / 2 - 0.1, -(min(ys) + max(ys)) / 2 - 0.02)
    pos = [(x + shift[0], y + shift[1]) for x, y in pos]
    cells = [hex_at(p) for p in pos]
    for p, (q, s) in zip(pos, cells):
        inner = HEX_R * math.sqrt(3) / 2  # inradius
        corners = hex_corners(q, s)
        margin = min(segment_distance(p, a, b) for a, b in zip(corners, corners[1:] + corners[:1]))
        check(margin > 0.25 * inner, f"{constant_id}: spindle vertex too near a hexagon's edge")
    check(all(hex_color(*cells[i]) != hex_color(*cells[j]) for i, j in edges), f"{constant_id}: coloring isn't proper on the spindle")
    w, h = 1.45, 1.2
    svg = Svg(-w, -h, w, h)
    svg.defs.append(f'<clipPath id="plane"><rect{attrs(x=svg.x(-w), y=svg.y(h), width=2 * w * svg.scale, height=2 * h * svg.scale, rx=6)}/></clipPath>')
    tiles = []
    for q in range(-6, 7):
        for s in range(-5, 6):
            cx, cy = hex_center(q, s)
            if abs(cx) < w + HEX_R and abs(cy) < h + HEX_R:
                tiles.append(svg.polygon(hex_corners(q, s), fill=SEVEN[hex_color(q, s)]))
    svg.add(svg.group(tiles, clip_path="url(#plane)", fill_opacity=0.45, stroke="white", stroke_width=1.5))
    svg.add(svg.group((svg.line(pos[i], pos[j]) for i, j in edges), stroke=INK, stroke_width=2, stroke_linecap="round"))
    svg.add(svg.group((svg.circle(p, 6 / svg.scale, fill=SEVEN[hex_color(*c)]) for p, c in zip(pos, cells)), stroke="white", stroke_width=2))
    return svg


############
# Families #
#####################
# Analytic functions #
#####################

def debruijn_newman_h(lams: Sequence[float], xs: Sequence[float]) -> list[list[float]]:
    """H_λ(x) = ∫₀^∞ e^{λu²} Φ(u) cos(xu) du for real x, by the trapezoid rule:
    Φ(u) is below 10⁻²⁰⁰ for u > 1.2, and the values keep their sign and a
    few digits for x up to about 105 in double precision."""
    import numpy as np
    u = np.linspace(0, 1.2, 4001)
    k = np.arange(1, 12)[:, None]
    phi = ((2 * np.pi ** 2 * k ** 4 * np.exp(9 * u) - 3 * np.pi * k ** 2 * np.exp(5 * u))
           * np.exp(-np.pi * k ** 2 * np.exp(4 * u))).sum(axis=0)
    weights = np.full(len(u), u[1] - u[0])
    weights[[0, -1]] /= 2
    cosines = np.cos(np.outer(xs, u))
    return [list(cosines @ (np.exp(lam * u ** 2) * phi * weights)) for lam in lams]


def zero_curves(xs: Sequence[float], ys: Sequence[float], values: Sequence[Sequence[float]]) -> list[list[tuple[float, float]]]:
    """The curves where values[i][j], sampled at (xs[j], ys[i]), is zero, by
    marching squares, joined into polylines."""
    def crossing(p: tuple[float, float, float], q: tuple[float, float, float]) -> tuple[float, float]:
        t = p[2] / (p[2] - q[2])
        return (p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1]))
    segments = []
    for i in range(len(ys) - 1):
        for j in range(len(xs) - 1):
            corners = [(xs[j], ys[i], values[i][j]), (xs[j + 1], ys[i], values[i][j + 1]),
                       (xs[j + 1], ys[i + 1], values[i + 1][j + 1]), (xs[j], ys[i + 1], values[i + 1][j])]
            points = [crossing(corners[e], corners[(e + 1) % 4]) for e in range(4)
                      if (corners[e][2] > 0) != (corners[(e + 1) % 4][2] > 0)]
            if len(points) == 2:
                segments.append(points)
            elif len(points) == 4:  # A saddle: pair the crossings around the corners whose sign the center has
                center = sum(c[2] for c in corners) > 0
                if (corners[0][2] > 0) == center:
                    segments += [[points[0], points[1]], [points[2], points[3]]]
                else:
                    segments += [[points[3], points[0]], [points[1], points[2]]]
    # Join segments that share endpoints
    key = lambda p: (round(p[0], 9), round(p[1], 9))
    ends: dict[tuple[float, float], list[int]] = {}
    for n, (p, q) in enumerate(segments):
        ends.setdefault(key(p), []).append(n)
        ends.setdefault(key(q), []).append(n)
    used = [False] * len(segments)
    curves = []
    for n in range(len(segments)):
        if used[n]:
            continue
        used[n] = True
        curve = list(segments[n])
        for forward in (True, False):
            while True:
                end = curve[-1] if forward else curve[0]
                nexts = [m for m in ends[key(end)] if not used[m]]
                if not nexts:
                    break
                used[nexts[0]] = True
                p, q = segments[nexts[0]]
                point = q if key(p) == key(end) else p
                if forward:
                    curve.append(point)
                else:
                    curve.insert(0, point)
        curves.append(curve)
    return curves


def render_debruijn_newman(constant_id: str) -> Svg | None:
    """The real zeros of H_λ(x) as λ varies. At λ = 0 they're twice the
    heights of the zeros of the Riemann zeta function on the critical line.
    Going down, neighboring zeros meet and leave the real line; Λ is the
    least λ above which all the zeros are real, and the band shows its
    current bounds, or a line its value once it's known."""
    import mpmath
    with open("_data/constants.yml") as file:
        constant = yaml.safe_load(file)[constant_id]
    low, high = constant["lower_bound"]["decimal_approx"], constant["upper_bound"]["decimal_approx"]
    xmin, xmax, lmin, lmax, stretch = 40.0, 104.0, -10.0, 1.0, 4.0  # λ is drawn `stretch` times larger than x
    xs = [xmin + (xmax - xmin) * j / 640 for j in range(641)]
    lams = [lmin + (lmax - lmin) * i / 220 for i in range(221)]
    values = debruijn_newman_h(lams, xs)
    # The zeros at λ = 0 are twice those of zeta
    row = values[lams.index(0.0)]
    zeros = [xs[j] - row[j] * (xs[j + 1] - xs[j]) / (row[j + 1] - row[j])
             for j in range(len(xs) - 1) if (row[j] > 0) != (row[j + 1] > 0)]
    expected = [2 * float(mpmath.zetazero(n).imag) for n in range(1, 30)]
    expected = [z for z in expected if xmin < z < xmax]
    check(len(zeros) == len(expected) and all(abs(a - b) < 0.05 for a, b in zip(zeros, expected)),
          f"{constant_id}: the zeros of H_0 aren't twice those of zeta")
    svg = Svg(xmin, lmin * stretch, xmax, lmax * stretch)
    if high > low:
        svg.add(svg.rect(xmin, low * stretch, xmax - xmin, (high - low) * stretch, fill=PALETTE[1], fill_opacity=0.35))
        svg.add(svg.line((xmin, 0), (xmax, 0), stroke=INK, stroke_width=1, stroke_dasharray="4 3"))
    else:  # Known exactly: a line at the value
        svg.add(svg.line((xmin, low * stretch), (xmax, low * stretch), stroke=PALETTE[1], stroke_width=4))
    curves = zero_curves(xs, [lam * stretch for lam in lams], values)
    svg.add(svg.group((svg.polyline(c) for c in curves), fill="none", stroke=EDGE, stroke_width=2,
                      stroke_linejoin="round", stroke_linecap="round"))
    svg.add(svg.group((svg.circle((z, 0), 3 / svg.scale) for z in zeros), fill=INK, stroke="white", stroke_width=1))
    return svg


#########
# Sphere #
#########

def render_tammes(constant_id: str, n: int) -> Svg | None:
    """The witness points on the sphere, each two at least the bound apart,
    with the great-circle arcs between the closest pairs. Points and arcs on
    the far side are faint."""
    cert = witness(constant_id, "lower")
    if cert is None:
        return None
    vectors = [[float(c) for c in v] for v in read_rational_vectors(read_witness_data(cert))]
    points = [[c / math.sqrt(sum(x * x for x in v)) for c in v] for v in vectors]
    if n <= 3:
        # Turn the line or plane of the points toward the viewer, so that they
        # aren't drawn on the rim: the axis through them (n = 2) or the normal
        # to their plane (n = 3) goes to the z axis
        p, q = points[0], points[-1]
        axis = p if n == 2 else [p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0]]
        axis = [c / math.sqrt(sum(x * x for x in axis)) for c in axis]
        # Rotate about k = axis × z by the angle between them (Rodrigues)
        k = [axis[1], -axis[0], 0.0]
        sin_t, cos_t = math.sqrt(sum(x * x for x in k)), axis[2]
        if sin_t > 1e-12:
            k = [c / sin_t for c in k]

            def turn(v: list[float]) -> list[float]:
                kv = sum(a * b for a, b in zip(k, v))
                cross = [k[1] * v[2] - k[2] * v[1], k[2] * v[0] - k[0] * v[2], k[0] * v[1] - k[1] * v[0]]
                return [v[i] * cos_t + cross[i] * sin_t + k[i] * kv * (1 - cos_t) for i in range(3)]
            points = [turn(v) for v in points]
    cosines = {(i, j): sum(a * b for a, b in zip(points[i], points[j])) for i, j in itertools.combinations(range(n), 2)}
    least = math.degrees(math.acos(max(-1.0, min(1.0, max(cosines.values())))))
    check(least >= cert["approx"] - 1e-9, f"{constant_id}: points are closer than the bound")
    # Pairs within a hair of the least angle, the contacts of the configuration
    # (none for antipodal points, which have no one arc between them)
    contacts = [pair for pair, c in cosines.items()
                if math.degrees(math.acos(max(-1.0, min(1.0, c)))) < min(least + 1e-3, 179.9)]

    def view(p: Sequence[float]) -> list[float]:
        # Turn the sphere a little so that few points are exactly on the rim
        a, b = math.radians(20), math.radians(-25)
        x, y, z = p
        x, y = x * math.cos(a) - y * math.sin(a), x * math.sin(a) + y * math.cos(a)
        y, z = y * math.cos(b) - z * math.sin(b), y * math.sin(b) + z * math.cos(b)
        return [x, y, z]  # y is depth: negative is in front

    m = 1.08
    svg = Svg(-m, -m, m, m)
    svg.defs.append('<radialGradient id="ball" cx="0.38" cy="0.32" r="0.8">'
                    f'<stop offset="0" stop-color="white"/><stop offset="0.5" stop-color="{FILL}"/>'
                    '<stop offset="1" stop-color="#9fb8d8"/></radialGradient>')
    svg.add(svg.circle((0, 0), 1, fill="url(#ball)", stroke=INK, stroke_width=1.5))
    back, front = [], []
    for i, j in contacts:
        p, q = points[i], points[j]
        theta = math.acos(max(-1.0, min(1.0, cosines[i, j])))
        arc = []
        for k in range(25):
            s = k / 24
            w1, w2 = math.sin((1 - s) * theta) / math.sin(theta), math.sin(s * theta) / math.sin(theta)
            arc.append(view([w1 * a + w2 * b for a, b in zip(p, q)]))
        # Split the arc where it crosses the rim, so each part is all front or back
        part = [arc[0]]
        for a, b in zip(arc, arc[1:]):
            if (a[1] < 0) != (b[1] < 0):
                (front if a[1] < 0 else back).append(part)
                part = [a]
            part.append(b)
        (front if part[-1][1] < 0 else back).append(part)
    svg.add(svg.group((svg.polyline([(p[0], p[2]) for p in part]) for part in back),
                      fill="none", stroke=EDGE, stroke_width=1, stroke_opacity=0.3, stroke_linecap="round"))
    dots = [view(p) for p in points]
    svg.add(svg.group((svg.circle((p[0], p[2]), 0.035) for p in dots if p[1] >= 0), fill=EDGE, fill_opacity=0.3))
    svg.add(svg.group((svg.polyline([(p[0], p[2]) for p in part]) for part in front),
                      fill="none", stroke=EDGE, stroke_width=1.75, stroke_linecap="round"))
    svg.add(svg.group((svg.circle((p[0], p[2]), 0.045) for p in dots if p[1] < 0), fill=PALETTE[1], stroke="white", stroke_width=1))
    return svg


def covering_radius(points: Sequence[Sequence[float]]) -> float:
    """The covering radius, in degrees, of points on the unit sphere: the
    largest angle from a point of the sphere to the nearest of them. It's
    reached at a vertex of their spherical Voronoi diagram, the pole of the
    circle through three of the points that has none of them inside."""
    if len(points) == 2:  # Antipodal points: the equator is 90° from both
        check(math.isclose(sum(x * y for x, y in zip(*points)), -1), "two points that aren't antipodal don't cover the sphere")
        return 90.0
    best = 0.0
    for a, b, c in itertools.combinations(points, 3):
        u, v = [x - y for x, y in zip(b, a)], [x - y for x, y in zip(c, a)]
        normal = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
        length = math.sqrt(sum(x * x for x in normal))
        if length < 1e-12:
            continue
        for sign in (1, -1):
            pole = [sign * x / length for x in normal]
            cos = sum(x * y for x, y in zip(pole, a))
            if all(sum(x * y for x, y in zip(pole, p)) <= cos + 1e-9 for p in points):
                best = max(best, math.degrees(math.acos(max(-1.0, min(1.0, cos)))))
    return best


def spherical_covering(n: int) -> list[list[float]] | None:
    """Coverings of the sphere by n equal caps that are known to be optimal,
    as the caps' centers. For n = 8, 10 and 14 they're Hardin, Sloane and
    Smith's coverings (neilsloane.com/coverings), to six decimals."""
    phi = (1 + math.sqrt(5)) / 2
    equator = lambda k: [[math.cos(2 * math.pi * i / k), math.sin(2 * math.pi * i / k), 0] for i in range(k)]
    configurations = {
        2: [[0, 0, 1], [0, 0, -1]],
        3: equator(3),
        4: [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]],
        # Schütte: the poles and n - 2 points on the equator
        5: [[0, 0, 1], [0, 0, -1]] + equator(3),
        6: [[s * (i == k) for k in range(3)] for i in range(3) for s in (1, -1)],
        7: [[0, 0, 1], [0, 0, -1]] + equator(5),
        8: [[-0.063566, -0.728177, 0.682435], [-0.198955, 0.549124, -0.811714], [0.644461, 0.010473, 0.764566],
            [-0.499328, 0.635703, 0.588688], [-0.206944, -0.752839, -0.624826], [0.761849, -0.456650, -0.459409],
            [-0.997148, -0.068413, 0.031870], [0.559631, 0.810779, -0.171609]],
        10: [[-0.521407, 0.575998, -0.629572], [0.448743, 0.879184, 0.160201], [-0.576903, 0.684330, 0.445955],
             [-0.525521, -0.344639, 0.777850], [0.525521, 0.344639, -0.777850], [0.468322, 0.071631, 0.880650],
             [-0.903678, -0.357139, -0.236257], [0.956763, -0.290489, -0.014821], [-0.013387, -0.593676, -0.804593],
             [0.141547, -0.969839, 0.198437]],
        12: [v for a, b in itertools.product((1, -1), repeat=2)
             for v in ([0, a, b * phi], [a, b * phi, 0], [b * phi, 0, a])],
        14: [[0.403970, -0.417255, -0.814068], [-0.272244, 0.362863, -0.891187], [-0.969361, -0.042478, -0.241938],
             [0.186345, 0.964949, -0.184797], [-0.666544, 0.047972, 0.743920], [-0.656668, 0.754066, -0.013134],
             [0.716664, 0.379288, -0.585264], [0.000703, 0.629610, 0.776911], [0.919242, -0.384783, 0.083282],
             [0.272244, -0.362863, 0.891187], [-0.540898, -0.750043, 0.380611], [0.251995, -0.966421, 0.050292],
             [-0.439042, -0.628138, -0.642405], [0.793596, 0.413232, 0.446592]],
    }
    if n not in configurations:
        return None
    return [[c / math.sqrt(sum(x * x for x in v)) for c in v] for v in configurations[n]]


def render_spherical_covering(constant_id: str, n: int) -> Svg | None:
    """The caps' centers on the sphere and the circles bounding the caps: a
    known optimal covering, or else the witness for the upper bound. Points
    and circles on the far side are faint."""
    points, value = spherical_covering(n), exact_value(constant_id)
    if points is not None and value is not None:
        r = covering_radius(points)
        # Within the rounding of the six-decimal coordinates
        check(len(points) == n and math.isclose(r, value, abs_tol=1e-4), f"{constant_id}: the covering doesn't match the value")
        r = value
    else:
        cert = witness(constant_id, "upper")
        if cert is None:
            return None
        points = [[float(c) for c in v] for v in read_rational_vectors(read_witness_data(cert))]
        r = covering_radius(points)
        check(r <= cert["approx"] + 1e-9, f"{constant_id}: the caps don't cover the sphere")

    def view(p: Sequence[float]) -> list[float]:
        # Turn the sphere a little so that few points are exactly on the rim
        a, b = math.radians(20), math.radians(-25)
        x, y, z = p
        x, y = x * math.cos(a) - y * math.sin(a), x * math.sin(a) + y * math.cos(a)
        y, z = y * math.cos(b) - z * math.sin(b), y * math.sin(b) + z * math.cos(b)
        return [x, y, z]  # y is depth: negative is in front

    # Turn the point nearest the front to face the viewer, a little off center,
    # so that its cap is seen whole: rotate it to the direction that the view
    # takes to (0.25, -1, 0.3), about their common normal (Rodrigues)
    target = [0.25, -1.0, 0.3]
    a, b = math.radians(20), math.radians(-25)
    x, y, z = target
    y, z = y * math.cos(-b) - z * math.sin(-b), y * math.sin(-b) + z * math.cos(-b)
    x, y = x * math.cos(-a) - y * math.sin(-a), x * math.sin(-a) + y * math.cos(-a)
    target = [c / math.sqrt(x * x + y * y + z * z) for c in (x, y, z)]
    start = min(points, key=lambda p: view(p)[1])
    k = [start[1] * target[2] - start[2] * target[1], start[2] * target[0] - start[0] * target[2],
         start[0] * target[1] - start[1] * target[0]]
    sin_t, cos_t = math.sqrt(sum(c * c for c in k)), sum(p * q for p, q in zip(start, target))
    if sin_t > 1e-12:
        k = [c / sin_t for c in k]

        def turn(v: Sequence[float]) -> list[float]:
            kv = sum(p * q for p, q in zip(k, v))
            cross = [k[1] * v[2] - k[2] * v[1], k[2] * v[0] - k[0] * v[2], k[0] * v[1] - k[1] * v[0]]
            return [v[i] * cos_t + cross[i] * sin_t + k[i] * kv * (1 - cos_t) for i in range(3)]
        points = [turn(p) for p in points]

    m = 1.08
    svg = Svg(-m, -m, m, m)
    svg.defs.append('<radialGradient id="ball" cx="0.38" cy="0.32" r="0.8">'
                    f'<stop offset="0" stop-color="white"/><stop offset="0.5" stop-color="{FILL}"/>'
                    '<stop offset="1" stop-color="#9fb8d8"/></radialGradient>')
    svg.add(svg.circle((0, 0), 1, fill="url(#ball)", stroke=INK, stroke_width=1.5))
    back, front = [], []
    t = math.radians(r)
    for p in points:
        # Two unit vectors orthogonal to p, spanning the plane of the circle
        q = [1.0, 0.0, 0.0] if abs(p[0]) < 0.9 else [0.0, 1.0, 0.0]
        u = [p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0]]
        u = [x / math.sqrt(sum(y * y for y in u)) for x in u]
        v = [p[1] * u[2] - p[2] * u[1], p[2] * u[0] - p[0] * u[2], p[0] * u[1] - p[1] * u[0]]
        circle = [view([p[i] * math.cos(t) + (u[i] * math.cos(s) + v[i] * math.sin(s)) * math.sin(t) for i in range(3)])
                  for s in (2 * math.pi * k / 96 for k in range(97))]
        # Split the circle where it crosses the rim, so each part is all front or back
        part = [circle[0]]
        for a, b in zip(circle, circle[1:]):
            if (a[1] < 0) != (b[1] < 0):
                (front if a[1] < 0 else back).append(part)
                part = [a]
            part.append(b)
        (front if part[-1][1] < 0 else back).append(part)
    svg.add(svg.group((svg.polyline([(p[0], p[2]) for p in part]) for part in back),
                      fill="none", stroke=EDGE, stroke_width=1, stroke_opacity=0.3, stroke_linecap="round"))
    dots = [view(p) for p in points]
    svg.add(svg.group((svg.circle((p[0], p[2]), 0.035) for p in dots if p[1] >= 0), fill=EDGE, fill_opacity=0.3))
    svg.add(svg.group((svg.polyline([(p[0], p[2]) for p in part]) for part in front),
                      fill="none", stroke=EDGE, stroke_width=1.75, stroke_linecap="round"))
    svg.add(svg.group((svg.circle((p[0], p[2]), 0.045) for p in dots if p[1] < 0), fill=PALETTE[1], stroke="white", stroke_width=1))
    return svg


##############
# Moving sofa #
##############

# Gerver's sofa, from Romik's explicit solution (arXiv:1606.08111, Table 1):
# the hallway's rotation path x(t) for 0 <= t <= π/2, in five pieces
GERVER_PHI = 0.039177364790083641
GERVER_THETA = 0.681301509382724894
GERVER_PIECES = {
    "a": (1.210322422072688751, -0.25), "b": (-0.527624598026784624, 0.920258385160637622),
    "c": (0.626045522848465867, -0.944750803946430751), "d": (1.313022761424232933, -0.525382670414554437),
    "e": (1.210322422072688751, 0.25),
}
GERVER_KAPPA = [(-0.210322422072688751, 0.25), (-0.919179292771593322, 0.472406619750805465),
                (-0.613763229430251668, 0.889626479003221860), (-0.308347166088910014, 0.472406619750805465),
                (-1.017204036787814585, 0.25)]


def gerver_path(t: float) -> tuple[float, float]:
    """Romik's rotation path x(t) for Gerver's sofa."""
    phi, theta, half = GERVER_PHI, GERVER_THETA, math.pi / 2
    c, s = math.cos(t), math.sin(t)
    (a1, a2), (b1, b2), (c1, c2), (d1, d2), (e1, e2) = GERVER_PIECES.values()
    if t < phi:
        v, k = (a1 * c + a2 * s - 1, -a2 * c + a1 * s - 0.5), GERVER_KAPPA[0]
    elif t < theta:
        v, k = (-t * t / 4 + b1 * t + b2, t / 2 - b1 - 1), GERVER_KAPPA[1]
    elif t <= half - theta:
        v, k = (c1 - t, c2 + t), GERVER_KAPPA[2]
    elif t <= half - phi:
        v, k = (-t / 2 + d1 - 1, -t * t / 4 + d1 * t + d2), GERVER_KAPPA[3]
    else:
        v, k = (e1 * c + e2 * s - 0.5, -e2 * c + e1 * s - 1), GERVER_KAPPA[4]
    return c * v[0] - s * v[1] + k[0], s * v[0] + c * v[1] + k[1]


def gerver_sofa(columns: int = 1200, times: int = 4000) -> list[tuple[float, float]]:
    """The boundary of Gerver's sofa, as the shape that stays in the hallway
    x(t) + R_t(L) for every t (Romik, eq. (6)), where L is the hallway
    {x <= 1, 0 <= y <= 1} ∪ {0 <= x <= 1, y <= 1}. Each vertical line meets
    it in an interval, below the outer walls and above the notch carved by the
    inner corner, computed for sampled t. Returns the polygon, top then
    bottom."""
    import numpy as np
    ts = np.linspace(0, math.pi / 2, times + 1)
    path = np.array([gerver_path(t) for t in ts])
    X = np.linspace(-2.25, 1, columns + 1)[:, None]
    c, s = np.cos(ts)[None, :], np.sin(ts)[None, :]
    dx, x1 = X - path[:, 0][None, :], path[:, 1][None, :]
    with np.errstate(divide="ignore", invalid="ignore"):
        # In the hallway's frame, a point is at (c dx + s dy, -s dx + c dy)
        # with dy = y - x1: that's at most 1 in both, and not negative in both
        upper = np.minimum(np.where(s > 1e-12, (1 - c * dx) / s + x1, np.where(1 - c * dx >= 0, np.inf, -np.inf)).min(1),
                           np.where(c > 1e-12, (1 + s * dx) / c + x1, np.where(1 + s * dx >= 0, np.inf, -np.inf)).min(1))
        notch = np.minimum(np.where(s > 1e-12, -c * dx / s + x1, np.where(-c * dx > 0, np.inf, -np.inf)),
                           np.where(c > 1e-12, s * dx / c + x1, np.where(s * dx > 0, np.inf, -np.inf))).max(1)
    upper, lower = np.minimum(upper, 1), np.maximum(notch, 0)
    keep = upper > lower
    xs = X[:, 0][keep]
    return list(zip(xs, upper[keep])) + list(zip(xs[::-1], lower[keep][::-1]))


def render_moving_sofa(constant_id: str) -> Svg | None:
    """Gerver's sofa going around the corner of the hallway: where it starts,
    halfway round, and where it ends."""
    polygon = gerver_sofa(columns=400)
    area = abs(sum(x0 * y1 - x1 * y0 for (x0, y0), (x1, y1) in zip(polygon, polygon[1:] + polygon[:1])) / 2)
    value = exact_value(constant_id)
    check(value is not None and abs(area - value) < 2e-3, f"{constant_id}: the sofa's area isn't the value")
    half = math.pi / 2

    def pose(t: float, shift: tuple[float, float]) -> list[tuple[float, float]]:
        # The sofa in the hallway's frame at time t: R_{-t}(p - x(t)), moved along the arm
        x0, y0 = gerver_path(t)
        c, s = math.cos(t), math.sin(t)
        return [(c * (x - x0) + s * (y - y0) + shift[0], -s * (x - x0) + c * (y - y0) + shift[1]) for x, y in polygon]

    xmin, ymin = -4.6, -4.6
    svg = Svg(xmin, ymin, 1.15, 1.15)
    svg.add(svg.polygon([(xmin, 0), (0, 0), (0, ymin), (1, ymin), (1, 1), (xmin, 1)], fill=MUTED, fill_opacity=0.35))
    svg.add(svg.group([svg.polygon(pose(0, (-1.3, 0))), svg.polygon(pose(half, (0, -1.3)))],
                      fill=FILL, fill_opacity=0.6, stroke=EDGE, stroke_width=1, stroke_dasharray="4 3"))
    svg.add(svg.polygon(pose(math.pi / 4, (0, 0)), fill=FILL, stroke=EDGE, stroke_width=2, stroke_linejoin="round"))
    svg.add(svg.polyline([(xmin, 1), (1, 1), (1, ymin)], fill="none", stroke=INK, stroke_width=2.5, stroke_linejoin="round"))
    svg.add(svg.polyline([(xmin, 0), (0, 0), (0, ymin)], fill="none", stroke=INK, stroke_width=2.5, stroke_linejoin="round"))
    return svg


############################
# Lebesgue universal cover #
############################

def clip(polygon: list[tuple[float, float]], n: tuple[float, float], c: float) -> list[tuple[float, float]]:
    """The part of a convex polygon where n · p <= c."""
    out = []
    for p, q in zip(polygon, polygon[1:] + polygon[:1]):
        dp, dq = n[0] * p[0] + n[1] * p[1] - c, n[0] * q[0] + n[1] * q[1] - c
        if dp <= 0:
            out.append(p)
        if dp * dq < 0:
            t = dp / (dp - dq)
            out.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
    return out


def render_lebesgue_cover(constant_id: str) -> Svg | None:
    """Pál's universal cover: the regular hexagon of width 1, with the corners
    C and E cut off by two sides of a copy rotated by 30°, holding a disk of
    diameter 1 and a Reuleaux triangle of width 1."""
    def polar(r: float, deg: float) -> tuple[float, float]:
        return (r * math.cos(math.radians(deg)), r * math.sin(math.radians(deg)))

    # Corners A to F clockwise from the top
    hexagon = [polar(1 / math.sqrt(3), 90 - 60 * i) for i in range(6)]
    cover = hexagon
    for deg in (-30, -150):  # toward corners C and E
        cover = clip(cover, polar(1, deg), 0.5)
    area = abs(sum(x0 * y1 - x1 * y0 for (x0, y0), (x1, y1) in zip(cover, cover[1:] + cover[:1])) / 2)
    check(abs(area - (2 - 2 / math.sqrt(3))) < 1e-12, f"{constant_id}: Pál's cover doesn't have area 2 - 2/√3")

    # The Reuleaux triangle with vertices at B, D and F: each arc is centered at the opposite vertex
    b, d, f = hexagon[1], hexagon[3], hexagon[5]
    reuleaux = []
    for center, start in ((f, b), (b, d), (d, f)):
        a0 = math.atan2(start[1] - center[1], start[0] - center[0])
        reuleaux += [(center[0] + math.cos(a0 - math.pi / 3 * k / 60), center[1] + math.sin(a0 - math.pi / 3 * k / 60)) for k in range(60)]
    sides = list(zip(cover, cover[1:] + cover[:1]))
    for x, y in reuleaux:
        check(all((q[0] - p[0]) * (y - p[1]) - (q[1] - p[1]) * (x - p[0]) <= 1e-9 for p, q in sides),
              f"{constant_id}: the Reuleaux triangle isn't in the cover")

    r = 1 / math.sqrt(3)
    svg = Svg(-0.5, -r, 0.5, r)
    svg.add(svg.polygon(hexagon, fill="none", stroke=INK, stroke_width=1.5, stroke_dasharray="4 3", stroke_linejoin="round"))
    svg.add(svg.polygon(cover, fill=FILL, stroke=EDGE, stroke_width=2, stroke_linejoin="round"))
    svg.add(svg.circle((0, 0), 0.5, fill="none", stroke=PALETTE[1], stroke_width=1.5))
    svg.add(svg.polygon(reuleaux, fill="none", stroke=PALETTE[2], stroke_width=1.5, stroke_linejoin="round"))
    return svg


#######################
# Moser's worm problem #
#######################

def keller_quadrilateral() -> list[tuple[Fraction, Fraction]]:
    """Keller's convex cover for unit arcs (arXiv:2609.21968, Eq. 4.1): the
    set {x : n_i · x <= h_i} with n_i = ((1 - s²)/(1 + s²), 2s/(1 + s²)),
    as exact vertices, counterclockwise."""
    sigmas = [Fraction(-631, 58), Fraction(-1), Fraction(7, 16), Fraction(37, 56)]
    hs = [Fraction(0), Fraction(0), Fraction(130783, 250000), Fraction(446199, 1000000)]
    normals = [((1 - s * s) / (1 + s * s), 2 * s / (1 + s * s)) for s in sigmas]
    # Each vertex is where two sides meet: sides 1 and 0 at the origin, then
    # clockwise 0 and 3, 3 and 2, 2 and 1
    vertices = []
    for i, j in ((1, 0), (0, 3), (3, 2), (2, 1)):
        (a, b), (c, d) = normals[i], normals[j]
        det = a * d - b * c
        vertices.append(((hs[i] * d - b * hs[j]) / det, (a * hs[j] - hs[i] * c) / det))
    for x, y in vertices:
        check(all(n[0] * x + n[1] * y <= h for n, h in zip(normals, hs)), "Keller's quadrilateral: a vertex is outside")
    return vertices[::-1]


def render_moser_worm(constant_id: str) -> Svg | None:
    """Keller's quadrilateral cover, checked against the bound's exact area,
    holding three unit arcs, each checked to fit: a segment along the long
    diagonal, and a semicircle and a right angle with arms of 1/2, placed by a
    search."""
    vertices = keller_quadrilateral()
    area = sum(x0 * y1 - x1 * y0 for (x0, y0), (x1, y1) in zip(vertices, vertices[1:] + vertices[:1])) / 2
    check(area == Fraction(7170601298323360123534337, 29109471743520000000000000),
          f"{constant_id}: Keller's quadrilateral doesn't have the area of the bound")
    quad = [(float(x), float(y)) for x, y in vertices]
    sides = list(zip(quad, quad[1:] + quad[:1]))

    def slack(points: Sequence[Sequence[float]]) -> float:
        # Least distance inside the (counterclockwise) quadrilateral, negative if outside
        return min(((q[0] - p[0]) * (y - p[1]) - (q[1] - p[1]) * (x - p[0])) / math.dist(p, q)
                   for x, y in points for p, q in sides)

    # A unit segment fits only near the long diagonal, of length about 1.0157:
    # put it there, centered
    a, b = max(((quad[0], quad[2]), (quad[1], quad[3])), key=lambda d: math.dist(*d))
    (ax, ay), (bx, by) = a, b
    t = (1 - 1 / math.dist(a, b)) / 2
    segment = [(ax + t * (bx - ax), ay + t * (by - ay)), (bx + t * (ax - bx), by + t * (ay - by))]
    # A semicircle and a right angle with arms of 1/2, each centered on its bounding box
    k = 120
    semicircle = [(math.cos(math.pi * i / k) / math.pi, math.sin(math.pi * i / k) / math.pi - 0.5 / math.pi) for i in range(k + 1)]
    corner = [(-0.25, 0.25), (-0.25, -0.25), (0.25, -0.25)]
    for worm in (segment, semicircle, corner):
        check(abs(sum(math.dist(p, q) for p, q in zip(worm, worm[1:])) - 1) < 1e-3, f"{constant_id}: an arc isn't of length 1")

    def place(worm: Sequence[tuple[float, float]], angle: float, cx: float, cy: float) -> list[tuple[float, float]]:
        c, s = math.cos(angle), math.sin(angle)
        return [(cx + c * x - s * y, cy + s * x + c * y) for x, y in worm]

    xs, ys = [p[0] for p in quad], [p[1] for p in quad]
    placed = [segment]
    for worm in (semicircle, corner):
        # The best placement on a grid, then refined by coordinate descent
        f, *v = max((slack(place(worm, math.radians(a), x, y)), math.radians(a), x, y)
                    for a in range(0, 360, 3)
                    for x in [min(xs) + (max(xs) - min(xs)) * i / 30 for i in range(31)]
                    for y in [min(ys) + (max(ys) - min(ys)) * i / 20 for i in range(21)])
        step = [0.02, 0.01, 0.01]
        while step[0] > 1e-6:
            moves = [v[:d] + [v[d] + sign * step[d]] + v[d + 1:] for d in range(3) for sign in (1, -1)]
            g, u = max((slack(place(worm, *u)), u) for u in moves)
            if g > f:
                f, v = g, u
            else:
                step = [x / 2 for x in step]
        placed.append(place(worm, *v))
    for worm in placed:
        check(slack(worm) > 0, f"{constant_id}: an arc doesn't fit in the cover")

    svg = Svg(min(xs), min(ys), max(xs), max(ys))
    svg.add(svg.polygon(quad, fill=FILL, stroke=EDGE, stroke_width=2, stroke_linejoin="round"))
    for i, worm in enumerate(placed):
        svg.add(svg.polyline(worm, fill="none", stroke=PALETTE[i + 1], stroke_width=2, stroke_linecap="round", stroke_linejoin="round"))
    return svg


def render_minimum_overlap(constant_id: str) -> Svg | None:
    """The witness for the best upper bound: a step function h on [0, 2], with
    integral 1 (the density of the set A), and below it its overlap with
    1 - h at each shift s in [-2, 2], with a dashed line at its largest value,
    which is checked against the bound. The overlap is piecewise linear
    between multiples of the step width, so its values there draw it exactly;
    both are averaged down to about one point per pixel."""
    cert = witness(constant_id, "upper")
    if cert is None:
        return None
    minimum_overlap_check_witness({}, "upper", cert["value"], cert)
    heights = read_steps(read_witness_data(cert))
    n = len(heights)
    h = np.array([float(x) for x in heights])
    # overlap(j w) = w sum_i h_i (1 - h_{i+j}), for j = -n..n
    shifts = np.concatenate([[0.0], np.correlate(1 - h, h, mode="full"), [0.0]]) * 2 / n
    peak = float(max_overlap(heights))
    check(abs(shifts.max() - peak) < 1e-9, f"{constant_id}: the overlap curve doesn't reach its maximum")

    def thin(xs: np.ndarray, ys: np.ndarray, k: int) -> list[tuple[float, float]]:
        step = max(1, len(xs) // k)
        return [(float(x), float(y)) for x, y in zip(xs[::step], ys[::step])] + [(float(xs[-1]), float(ys[-1]))]

    # Top: h on [0, 2], drawn over [-1, 1] to line up with the shifts below
    gap, scale = 0.35, 1.6   # the overlap is drawn 1.6 times taller
    base = -gap - peak * scale
    svg = Svg(-2, base - 0.05, 2, 1.02)
    blocks = max(1, n // 300)
    m = n // blocks
    mean = h[:m * blocks].reshape(m, blocks).mean(axis=1)
    if m * blocks < n:
        mean = np.append(mean, h[m * blocks:].mean())
    edges = np.linspace(-1, 1, len(mean) + 1)
    outline = [(-1.0, 0.0)] + [(float(x), float(y)) for a, b, y in zip(edges, edges[1:], mean) for x in (a, b)] + [(1.0, 0.0)]
    svg.add(svg.rect(-1, 0, 2, 1, fill="#f1f3f5"))
    svg.add(svg.polygon(outline, fill=FILL, stroke=EDGE, stroke_width=1, stroke_linejoin="round"))
    svg.add(svg.rect(-1, 0, 2, 1, fill="none", stroke=INK, stroke_width=1.5))
    xs = np.linspace(-2, 2, 2 * n + 1)
    curve = [(x, base + y * scale) for x, y in thin(xs, shifts, 600)]
    svg.add(svg.polygon([(-2, base)] + curve + [(2, base)], fill=PALETTE[1], fill_opacity=0.2))
    svg.add(svg.polyline(curve, fill="none", stroke=PALETTE[1], stroke_width=1.5, stroke_linejoin="round"))
    svg.add(svg.line((-2, base + peak * scale), (2, base + peak * scale), stroke=INK, stroke_width=1, stroke_dasharray="4 3"))
    svg.add(svg.line((-2, base), (2, base), stroke=INK, stroke_width=1.5))
    return svg

def _stored_witness(constant_id: str, bound: str) -> dict[str, Any] | None:
    """The strongest witness certificate kept here for a bound, leaving out
    attested ones whose witness is only linked."""
    certs = [c for c in certificates().values()
             if c["constant"] == constant_id and c["bound"] == bound and c["kind"] == "witness"
             and "file" in c["witness"] and c["witness"].get("format") != "generator"]
    if not certs:
        return None
    return (max if bound == "lower" else min)(certs, key=lambda c: c["approx"])


def _fft_correlate(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """∑_i a_i b_{i+k} for k = -(len(a) - 1), …, len(b) - 1, in floating
    point, for drawing only (the checker computes it exactly)."""
    size = 1 << (len(a) + len(b)).bit_length()
    out = np.fft.irfft(np.conj(np.fft.rfft(a, size)) * np.fft.rfft(b, size), size)
    return np.concatenate([out[size - len(a) + 1:], out[:len(b)]])


def _block_means(values: np.ndarray, count: int) -> np.ndarray:
    """values averaged in count consecutive blocks of nearly equal length (or
    left as they are, if there are fewer)."""
    return np.array([block.mean() for block in np.array_split(values, min(count, len(values)))])


def _steps_outline(left: float, right: float, means: np.ndarray, scale: float) -> list[tuple[float, float]]:
    edges = np.linspace(left, right, len(means) + 1)
    return [(left, 0.0)] + [(float(x), float(y) * scale) for a, b, y in zip(edges, edges[1:], means) for x in (a, b)] + [(right, 0.0)]


def _thin(xs: np.ndarray, ys: np.ndarray, k: int) -> list[tuple[float, float]]:
    """About k points of a curve, keeping the largest and smallest value of
    each stretch so that narrow peaks still show."""
    step = max(1, len(xs) // k)
    points = []
    for start in range(0, len(xs), step):
        seg = slice(start, min(start + step, len(xs)))
        lo, hi = start + int(np.argmin(ys[seg])), start + int(np.argmax(ys[seg]))
        for i in sorted({lo, hi}):
            points.append((float(xs[i]), float(ys[i])))
    points.append((float(xs[-1]), float(ys[-1])))
    return points


def render_autoconvolution(constant_id: str, signed: bool) -> Svg | None:
    """The witness for the best upper bound: a step function f on
    [-1/4, 1/4], and below it its autoconvolution f * f on [-1/2, 1/2],
    divided by (∫ f)², with dashed lines at its largest value (and smallest,
    for the signed constant), which the checker compares with the bound. The
    autoconvolution is linear between multiples of the step width, so its
    values there draw it exactly; f is averaged down to about 300 steps."""
    cert = _stored_witness(constant_id, "upper")
    if cert is None:
        return None
    check_witness = signed_autoconvolution_supremum_check_witness if signed else autoconvolution_supremum_check_witness
    check_witness({}, "upper", cert["value"], cert)
    heights = read_heights(cert, nonnegative=not signed)
    n = len(heights)
    peak = float(max_autoconvolution(heights, signed))
    v = np.array([float(x) for x in heights])
    v = v * (2 * n) / v.sum()   # integral 1
    # (f * f) at the knots -1/2 + k / (2n), k = 0..2n, is (1 / 2n) ∑_{i+j=k-1} v_i v_j
    conv = np.concatenate([[0.0], _fft_correlate(v[::-1], v)[:2 * n - 1], [0.0]]) / (2 * n)
    check(abs((np.abs(conv) if signed else conv).max() - peak) < 1e-6 * peak, f"{constant_id}: the autoconvolution doesn't reach its maximum")
    means = _block_means(v, 300)
    top = max(1e-9, float(np.abs(means).max()))
    low = float(min(0.0, means.min()))
    f_height, g_height, gap = 0.4, 0.45, 0.12   # panels, in units of t
    f_scale = f_height / (top - low)
    f_base = -low * f_scale   # where f = 0
    g_low = -peak if signed else 0.0
    g_scale = g_height / (peak - g_low)
    g_base = -gap - g_height   # bottom of the lower panel
    g_zero = g_base - g_low * g_scale
    svg = Svg(-0.5, g_base - 0.02, 0.5, f_height + 0.01)
    svg.add(svg.rect(-0.25, 0, 0.5, f_height, fill="#f1f3f5"))
    outline = [(x, f_base + y) for x, y in _steps_outline(-0.25, 0.25, means, f_scale)]
    svg.add(svg.polygon(outline, fill=FILL, stroke=EDGE, stroke_width=1, stroke_linejoin="round"))
    svg.add(svg.line((-0.25, f_base), (0.25, f_base), stroke=INK, stroke_width=1))
    svg.add(svg.rect(-0.25, 0, 0.5, f_height, fill="none", stroke=INK, stroke_width=1.5))
    xs = np.linspace(-0.5, 0.5, 2 * n + 1)
    curve = [(x, g_zero + y * g_scale) for x, y in _thin(xs, conv, 800)]
    svg.add(svg.polygon([(-0.5, g_zero)] + curve + [(0.5, g_zero)], fill=PALETTE[1], fill_opacity=0.2))
    svg.add(svg.polyline(curve, fill="none", stroke=PALETTE[1], stroke_width=1.5, stroke_linejoin="round"))
    for level in ([peak, -peak] if signed else [peak]):
        y = g_zero + level * g_scale
        svg.add(svg.line((-0.5, y), (0.5, y), stroke=INK, stroke_width=1, stroke_dasharray="4 3"))
    svg.add(svg.line((-0.5, g_zero), (0.5, g_zero), stroke=INK, stroke_width=1.5))
    return svg


def render_barnard_steinerberger(constant_id: str) -> Svg | None:
    """The witness for the best lower bound: a step function f from 0, and
    below it its autocorrelation ∫ f(x) f(x + t) dx for t in [0, 1], divided
    by (∫ f)², with a dashed line at its least value there, which the checker
    compares with the bound. The autocorrelation is linear between multiples
    of the step width, so its values there draw it exactly. f is averaged
    down to about 300 steps, and steps far taller than the rest, such as a
    spike at the left end, are drawn as arrows. Such a spike makes the
    autocorrelation near t = 0 far larger than elsewhere, so it's cut off at
    2.5 times its least value."""
    cert = _stored_witness(constant_id, "lower")
    if cert is None:
        return None
    barnard_steinerberger_check_witness({}, "lower", cert["value"], cert)
    k = cert["witness"]["cells_per_unit"]
    heights = read_heights(cert, nonnegative=True)
    n = len(heights)
    least = float(min_autocorrelation(heights, k))
    v = np.array([float(x) for x in heights])
    v = v * k / v.sum()   # integral 1
    corr = _fft_correlate(v, v)[n - 1:] / k   # at t = j / K, j = 0..n-1
    corr = np.concatenate([corr, np.zeros(max(0, k + 1 - n))])[:k + 1]
    check(abs(corr.min() - least) < 1e-6, f"{constant_id}: the autocorrelation doesn't reach its minimum")
    length = n / k
    spikes = v > 20 * np.percentile(v[v > 0], 90)
    body = np.where(spikes, 0.0, v)
    means = _block_means(body, 300)
    f_height, g_height, gap = 0.4, 0.45, 0.12
    f_scale = f_height / max(1e-9, float(means.max()))
    g_top = min(float(corr.max()), 2.5 * least)
    g_scale = g_height / g_top
    g_base = -gap - g_height
    svg = Svg(-0.02, g_base - 0.02, max(1.0, length) + 0.02, f_height + 0.08)
    svg.add(svg.rect(0, 0, length, f_height, fill="#f1f3f5"))
    svg.add(svg.polygon(_steps_outline(0, length, means, f_scale), fill=FILL, stroke=EDGE, stroke_width=1, stroke_linejoin="round"))
    for i in np.flatnonzero(spikes):
        x = (i + 0.5) / k
        svg.add(svg.line((x, 0), (x, f_height + 0.05), stroke=EDGE, stroke_width=2))
        svg.add(svg.polygon([(x - 0.012, f_height + 0.03), (x + 0.012, f_height + 0.03), (x, f_height + 0.065)], fill=EDGE))
    svg.add(svg.rect(0, 0, length, f_height, fill="none", stroke=INK, stroke_width=1.5))
    xs = np.linspace(0, 1, k + 1)
    curve = [(x, g_base + y * g_scale) for x, y in _thin(xs, np.minimum(corr, g_top), 800)]
    svg.add(svg.polygon([(0, g_base)] + curve + [(1, g_base)], fill=PALETTE[1], fill_opacity=0.2))
    svg.add(svg.polyline(curve, fill="none", stroke=PALETTE[1], stroke_width=1.5, stroke_linejoin="round"))
    svg.add(svg.line((0, g_base + least * g_scale), (1, g_base + least * g_scale), stroke=INK, stroke_width=1, stroke_dasharray="4 3"))
    svg.add(svg.line((0, g_base), (1, g_base), stroke=INK, stroke_width=1.5))
    return svg


def render_unit_distance(constant_id: str, n: int) -> Svg | None:
    """The witness points, with a segment for each pair at distance 1, which
    are counted exactly and checked against the bound."""
    cert = witness(constant_id, "lower")
    if cert is None:
        return None
    exact = read_points(read_witness_data(cert))
    check(len(exact) == n, f"{constant_id}: expected {n} points")
    edges = [(i, j) for i, j in itertools.combinations(range(n), 2)
             if (exact[i][0] - exact[j][0]) * (exact[i][0] - exact[j][0])
             + (exact[i][1] - exact[j][1]) * (exact[i][1] - exact[j][1]) == 1]
    check(len(edges) >= cert["value"], f"{constant_id}: fewer unit distances than the bound")
    pos = [(float(x), float(y)) for x, y in exact]
    # Turn the drawing so that its widest direction is horizontal
    cx, cy = sum(p[0] for p in pos) / n, sum(p[1] for p in pos) / n
    sxx = sum((p[0] - cx) ** 2 for p in pos)
    syy = sum((p[1] - cy) ** 2 for p in pos)
    sxy = sum((p[0] - cx) * (p[1] - cy) for p in pos)
    a = -0.5 * math.atan2(2 * sxy, sxx - syy)
    # Then by the least angle that makes an edge horizontal, which squares up symmetric drawings
    turns = [-math.atan2(pos[j][1] - pos[i][1], pos[j][0] - pos[i][0]) for i, j in edges]
    a += min(((b - a + math.pi / 2) % math.pi - math.pi / 2 for b in turns), key=abs, default=0)
    pos = [((p[0] - cx) * math.cos(a) - (p[1] - cy) * math.sin(a), (p[0] - cx) * math.sin(a) + (p[1] - cy) * math.cos(a)) for p in pos]
    xs, ys = [p[0] for p in pos], [p[1] for p in pos]
    m = 0.08 * max(max(xs) - min(xs), max(ys) - min(ys), 1)
    svg = Svg(min(xs) - m, min(ys) - m, max(xs) + m, max(ys) + m)
    width, radius = (1.5, 4.5) if n <= 15 else (1.2, 3.5)
    svg.add(svg.group((svg.line(pos[i], pos[j]) for i, j in edges),
                      stroke=EDGE, stroke_width=width, stroke_linecap="round"))
    svg.add(svg.group((svg.circle(p, radius / svg.scale) for p in pos), fill=INK, stroke="white", stroke_width=1))
    return svg


def render_equiangular_lines(constant_id: str, d: int) -> Svg | None:
    """The most equiangular lines in the plane and in space: three lines at
    60 degrees, and the six diagonals of the icosahedron, through a sphere,
    with the halves behind it faint. The lines are checked to be equiangular
    and as many as the constant's value."""
    if d == 2:
        units = [[math.cos(math.pi * k / 3), math.sin(math.pi * k / 3), 0.0] for k in range(3)]
    elif d == 3:
        phi = (1 + math.sqrt(5)) / 2
        units = [[0.0, 1.0, phi], [0.0, 1.0, -phi], [1.0, phi, 0.0], [1.0, -phi, 0.0], [phi, 0.0, 1.0], [-phi, 0.0, 1.0]]
        units = [[x / math.sqrt(1 + phi * phi) for x in v] for v in units]
    else:
        return None
    check(len(units) == exact_value(constant_id), f"{constant_id}: not the most lines")
    cosines = [abs(sum(a * b for a, b in zip(u, v))) for u, v in itertools.combinations(units, 2)]
    check(max(cosines) - min(cosines) < 1e-12 and max(cosines) < 1, f"{constant_id}: lines aren't equiangular")

    m = 1.08
    svg = Svg(-m, -m, m, m)
    if d == 2:
        svg.add(svg.circle((0, 0), 1, fill=FILL, stroke=INK, stroke_width=1.5))
        svg.add(svg.group((svg.line(u[:2], [-x for x in u[:2]]) for u in units),
                          stroke=EDGE, stroke_width=2.5, stroke_linecap="round"))
        svg.add(svg.group((svg.circle(p, 0.045) for u in units for p in (u[:2], [-x for x in u[:2]])), fill=EDGE))
        return svg

    def view(p: Sequence[float]) -> list[float]:
        # Turn the icosahedron so that no vertex is on the rim
        a, b = math.radians(14), math.radians(-22)
        x, y, z = p
        x, y = x * math.cos(a) - y * math.sin(a), x * math.sin(a) + y * math.cos(a)
        y, z = y * math.cos(b) - z * math.sin(b), y * math.sin(b) + z * math.cos(b)
        return [x, y, z]  # y is depth: negative is in front

    ends = [view([s * x for x in u]) for u in units for s in (1, -1)]
    back = [p for p in ends if p[1] > 0]
    front = [p for p in ends if p[1] <= 0]
    # Edges of the icosahedron join vertices at the least angle
    edges = [(p, q) for p, q in itertools.combinations(ends, 2) if sum(a * b for a, b in zip(p, q)) > 0.4]
    check(len(edges) == 30, f"{constant_id}: icosahedron should have 30 edges")
    svg.defs.append('<radialGradient id="ball" cx="0.38" cy="0.32" r="0.8">'
                    f'<stop offset="0" stop-color="white"/><stop offset="0.5" stop-color="{FILL}"/>'
                    '<stop offset="1" stop-color="#9fb8d8"/></radialGradient>')
    svg.add(svg.group((svg.line((p[0], p[2]), (q[0], q[2])) for p, q in edges if p[1] + q[1] > 0),
                      stroke=MUTED, stroke_width=1))
    svg.add(svg.group((svg.line((0, 0), (p[0], p[2])) for p in back), stroke=EDGE, stroke_width=2, stroke_opacity=0.45, stroke_linecap="round"))
    svg.add(svg.group((svg.circle((p[0], p[2]), 0.035) for p in back), fill=EDGE, fill_opacity=0.45))
    svg.add(svg.circle((0, 0), 1, fill="url(#ball)", fill_opacity=0.55, stroke=INK, stroke_width=1.5))
    svg.add(svg.group((svg.line((p[0], p[2]), (q[0], q[2])) for p, q in edges if p[1] + q[1] <= 0),
                      stroke=INK, stroke_width=0.75, stroke_opacity=0.35))
    svg.add(svg.group((svg.line((0, 0), (p[0], p[2])) for p in front), stroke=EDGE, stroke_width=2.5, stroke_linecap="round"))
    svg.add(svg.group((svg.circle((p[0], p[2]), 0.045) for p in front), fill=EDGE))
    return svg


def render_binary_code(constant_id: str, n: int, d: int) -> Svg | None:
    """The codewords of the best known code, one per row in increasing order,
    with a filled square for each 1, in side-by-side blocks of rows when there
    are many. Drawn only for codes of at most 2048 bits in all."""
    cert = witness(constant_id, "lower")
    if cert is None or cert["value"] * n > 2048:
        return None
    seeds = read_codewords(read_witness_data(cert), n)
    code = code_orbit_closure(seeds, read_code_symmetries(cert["witness"].get("symmetries", []), n), n)
    check(code.size == cert["value"], f"{constant_id}: wrong number of codewords")
    check(code.size < 2 or minimum_distance_from(code, code) >= d, f"{constant_id}: codewords too close")
    words = [format(int(w), f"0{n}b") for w in code]
    blocks = max(1, round(math.sqrt(len(words) / n)))
    rows = math.ceil(len(words) / blocks)
    gap = 1.0
    width = blocks * n + (blocks - 1) * gap
    svg = Svg(0, 0, width, rows)
    cells, ones = [], []
    for k, word in enumerate(words):
        x0, y = (k // rows) * (n + gap), rows - 1 - k % rows
        for i, bit in enumerate(word):
            (ones if bit == "1" else cells).append(svg.rect(x0 + i + 0.06, y + 0.06, 0.88, 0.88))
    radius = 1.5 if svg.scale >= 10 else 0.5
    svg.add(svg.group(cells, fill=MUTED, rx=radius))
    svg.add(svg.group(ones, fill=EDGE, rx=radius))
    return svg


def render_nonoverlapping_code(constant_id: str, n: int) -> Svg | None:
    """The codewords of the best known non-overlapping code, one per row in
    increasing order, with a filled square for each 1, in side-by-side blocks
    of rows when there are many. Drawn only for codes of at most 2048 bits in
    all."""
    cert = witness(constant_id, "lower")
    if cert is None or cert["value"] * n > 2048:
        return None
    total, code = read_code(witness_lines(cert), n)
    check(total == code.size == cert["value"], f"{constant_id}: wrong number of codewords")
    check(first_overlap(code, n) is None, f"{constant_id}: codewords overlap")
    words = [format(int(w), f"0{n}b") for w in code]
    blocks = max(1, round(math.sqrt(len(words) / n)))
    rows = math.ceil(len(words) / blocks)
    gap = 1.0
    width = blocks * n + (blocks - 1) * gap
    svg = Svg(0, 0, width, rows)
    cells, ones = [], []
    for k, word in enumerate(words):
        x0, y = (k // rows) * (n + gap), rows - 1 - k % rows
        for i, bit in enumerate(word):
            (ones if bit == "1" else cells).append(svg.rect(x0 + i + 0.06, y + 0.06, 0.88, 0.88))
    radius = 1.5 if svg.scale >= 10 else 0.5
    svg.add(svg.group(cells, fill=MUTED, rx=radius))
    svg.add(svg.group(ones, fill=EDGE, rx=radius))
    return svg


def render_covering_code(constant_id: str, q: int, n: int, R: int) -> Svg | None:
    """The codewords of the best known covering code, one per row in increasing
    order, with a square colored by each coordinate's value (gray for 0), in
    side-by-side blocks of rows when there are many. Drawn only for codes of at
    most 2048 coordinates in all, over alphabets with a color for each symbol."""
    cert = witness(constant_id, "upper")
    if cert is None or cert["value"] * n > 2048 or q - 1 > len(PALETTE):
        return None
    seeds = read_words(read_witness_data(cert), q, n)
    gens = read_words(cert["witness"].get("linear", []), q, n)
    span = np.zeros((1, n), dtype=np.int64)
    for g in gens:
        span = np.unique(np.concatenate([(span + a * g) % q for a in range(q)]), axis=0)
    code = np.unique(((seeds[:, None, :] + span[None, :, :]) % q).reshape(-1, n), axis=0)
    check(len(code) == cert["value"], f"{constant_id}: wrong number of codewords")
    check(covered_syndromes(code, np.eye(n, dtype=np.int64), R, q).all(), f"{constant_id}: not a covering")
    blocks = 1 if len(code) <= 3 * n else round(math.sqrt(len(code) / n))
    rows = math.ceil(len(code) / blocks)
    gap = 1.0
    width = blocks * n + (blocks - 1) * gap
    svg = Svg(0, 0, width, rows)
    cells: list[list[str]] = [[] for _ in range(q)]
    for k, word in enumerate(code):
        x0, y = (k // rows) * (n + gap), rows - 1 - k % rows
        for i, v in enumerate(word):
            cells[v].append(svg.rect(x0 + i + 0.06, y + 0.06, 0.88, 0.88))
    radius = 1.5 if svg.scale >= 10 else 0.5
    for v, color in enumerate([MUTED, *PALETTE[:q - 1]]):
        svg.add(svg.group(cells[v], fill=color, rx=radius))
    return svg


def render_covering_design(constant_id: str, v: int, k: int, t: int) -> Svg | None:
    """The blocks of the best known covering design, one per row in the order
    given, with a filled square for each of its points and gray for the
    others, in side-by-side columns of rows when there are many. Drawn only
    for designs of at most 2048 squares in all."""
    cert = witness(constant_id, "upper")
    if cert is None or cert["value"] * v > 2048:
        return None
    covering_design_check_witness({"v": v, "k": k, "t": t}, "upper", cert["value"], cert)
    blocks = read_blocks(read_witness_data(cert), v, k)
    columns = 1 if len(blocks) <= 3 * v else round(math.sqrt(len(blocks) / v))
    rows = math.ceil(len(blocks) / columns)
    gap = 1.0
    width = columns * v + (columns - 1) * gap
    svg = Svg(0, 0, width, rows)
    cells: list[list[str]] = [[], []]
    for b, block in enumerate(blocks):
        x0, y = (b // rows) * (v + gap), rows - 1 - b % rows
        points = set(block.tolist())
        for i in range(v):
            cells[i in points].append(svg.rect(x0 + i + 0.06, y + 0.06, 0.88, 0.88))
    radius = 1.5 if svg.scale >= 10 else 0.5
    svg.add(svg.group(cells[0], fill=MUTED, rx=radius))
    svg.add(svg.group(cells[1], fill=EDGE, rx=radius))
    return svg


########################
# Zarankiewicz numbers #
########################

def render_matmul_rank(constant_id: str, n: int, m: int, p: int) -> Svg | None:
    """The best known scheme for multiplying an n x m matrix A by an m x p
    matrix B: one column per multiplication, with the coefficients of A
    (n x m) at the top, of B (m x p) in the middle, and at the bottom where
    the product goes in A B (n x p, the transpose of w). Positive
    coefficients are blue and negative ones orange, lighter for magnitudes
    below 1 and darker above."""
    cert = witness(constant_id, "upper")
    if cert is None:
        return None
    matmul_rank_check_witness({"n": n, "m": m, "p": p}, "upper", cert["value"], cert)
    terms = []
    for line in read_witness_data(cert).splitlines():
        if line.strip():
            a, b, c = line.split(";")
            w = read_coefficients(c, p, n, "")
            terms.append([read_coefficients(a, n, m, ""), read_coefficients(b, m, p, ""),
                          {(i, k): x for (k, i), x in w.items()}])
    shapes = [(n, m), (m, p), (n, p)]
    gap, sep = 0.3, 1.2
    tile_w = max(m, p)
    tile_h = n + m + n + 2 * gap
    r = len(terms)

    def layout(k: int) -> tuple[float, float]:
        rows = -(-r // k)
        return k * tile_w + (k - 1) * sep, rows * tile_h + (rows - 1) * sep

    # As close to a 3:2 landscape as the rows allow, with the last row as full as possible
    cols = min(range(1, r + 1), key=lambda k: (abs(math.log(layout(k)[0] / layout(k)[1] / 1.5)) + ((-r) % k) / k))
    width, height = layout(cols)
    svg = Svg(0, 0, width, height)
    backgrounds = []
    classes: dict[str, list[str]] = {}
    for t, term in enumerate(terms):
        x0 = (t % cols) * (tile_w + sep)
        top = height - (t // cols) * (tile_h + sep)
        for matrix, (rows, columns) in zip(term, shapes):
            backgrounds.append(svg.rect(x0, top - rows, columns, rows))
            for (i, j), x in matrix.items():
                color = EDGE if x > 0 else PALETTE[1]
                if abs(x) < 1:
                    color = mix(color, "#ffffff", 0.5)
                elif abs(x) > 1:
                    color = mix(color, INK, 0.4)
                px, py = svg.x(x0 + j + 0.08), svg.y(top - i - 0.08)
                size = 0.84 * svg.scale
                classes.setdefault(color, []).append(f"M{num(px)} {num(py)}h{num(size)}v{num(size)}h-{num(size)}z")
            top -= rows + gap
    svg.add(svg.group(backgrounds, fill="#f1f3f5"))
    for color, cells in classes.items():
        svg.add(svg.path("".join(cells), fill=color))
    return svg


def render_zarankiewicz(constant_id: str, n: int, t: int) -> Svg | None:
    """The best known n x n matrix with no t x t submatrix of 1s, with a
    filled square for each 1."""
    cert = witness(constant_id, "lower")
    if cert is None:
        return None
    masks = read_matrix(read_witness_data(cert), n)
    check(sum(m.bit_count() for m in masks) == cert["value"], f"{constant_id}: wrong number of 1s")
    check(all_ones_rows(masks, t) is None, f"{constant_id}: has a {t} x {t} submatrix of 1s")
    if exact_value(constant_id) is not None:
        check(cert["value"] == exact_value(constant_id), f"{constant_id}: witness isn't optimal")
    svg = Svg(0, 0, n, n)
    cells, ones = [], []
    for i, mask in enumerate(masks):
        for j in range(n):
            (ones if mask >> j & 1 else cells).append(svg.rect(j + 0.06, n - 1 - i + 0.06, 0.88, 0.88))
    radius = 1.5 if svg.scale >= 10 else 0.5
    svg.add(svg.group(cells, fill=MUTED, rx=radius))
    svg.add(svg.group(ones, fill=EDGE, rx=radius))
    return svg


def render_hadamard_maxdet(constant_id: str, n: int) -> Svg | None:
    """The ±1 matrix of largest known determinant, with a filled square for
    each +1, for orders small enough to see the pattern."""
    cert = witness(constant_id, "lower")
    if cert is None or n > 31:
        return None
    rows = read_witness_data(cert).split()
    check(len(rows) == n and all(len(row) == n and set(row) <= {"+", "-"} for row in rows), f"{constant_id}: not an {n} x {n} matrix of + and -")
    check(abs(determinant([[1 if c == "+" else -1 for c in row] for row in rows])) >= cert["value"], f"{constant_id}: determinant too small")
    if exact_value(constant_id) is not None:
        check(float(cert["value"]) == exact_value(constant_id), f"{constant_id}: witness isn't optimal")
    svg = Svg(0, 0, n, n)
    minus, plus = [], []
    for i, row in enumerate(rows):
        for j, c in enumerate(row):
            (plus if c == "+" else minus).append(svg.rect(j + 0.06, n - 1 - i + 0.06, 0.88, 0.88))
    radius = 1.5 if svg.scale >= 10 else 0.5
    svg.add(svg.group(minus, fill=MUTED, rx=radius))
    svg.add(svg.group(plus, fill=EDGE, rx=radius))
    return svg


def render_ramsey_multiplicity(constant_id: str, t: int) -> Svg | None:
    """The coloring whose blow-ups give the best checked upper bound: a small
    graph's blow-up drawn as a two-coloring of a complete graph, or for a
    Cayley coloring, the red density of each group element on a grid, the
    elements split between rows and columns by their coordinates."""
    cert = witness(constant_id, "upper")
    if cert is None:
        return None
    value = parse_radical(cert["value"])
    if cert["witness"]["format"] == "graph6":
        adj = read_graph(cert)
        check((value - Radical({1: graph6_density(adj, t)})).sign() >= 0, f"{constant_id}: density above the value")
        if len(adj) > 4:
            return None
        # Three vertices for each vertex of the graph, blue inside the blocks
        m = 3
        blown = [0] * (m * len(adj))
        for u in range(m * len(adj)):
            for v in range(m * len(adj)):
                if adj[u // m] >> (v // m) & 1:
                    blown[u] |= 1 << v
        return draw_two_coloring(blown)
    moduli, red = read_cayley(read_witness_data(cert))
    check((value - Radical({1: cayley_density(moduli, red, t)})).sign() >= 0, f"{constant_id}: density above the value")
    split = len(moduli) // 2
    rows, cols = math.prod(moduli[:split]), math.prod(moduli[split:])
    svg = Svg(0, 0, cols, rows)
    blue, shades = [], []
    for k, g in enumerate(np.ndindex(*moduli)):
        i, j = divmod(k, cols)
        cell = svg.rect(j + 0.06, rows - 1 - i + 0.06, 0.88, 0.88)
        density = red.get(tuple(int(x) for x in g), Fraction(0))
        if density < 1:
            blue.append(cell)
        if density > 0:
            shades.append(svg.rect(j + 0.06, rows - 1 - i + 0.06, 0.88, 0.88, fill_opacity=f"{float(density):.3g}") if density < 1 else cell)
    svg.add(svg.group(blue, fill=PALETTE[1]))
    svg.add(svg.group(shades, fill=PALETTE[0]))
    return svg


############

def ints(constant_id: str, prefix: str) -> list[int]:
    return [int(x) for x in constant_id[len(prefix):].split("-")]


# Each family maps a constant ID to an image, or None if it can't draw that one
FAMILIES: dict[str, tuple[str, Callable[[str], Svg | None]]] = {
    "ramsey": ("ramsey-", lambda c: render_ramsey(c, *ints(c, "ramsey-"))),
    "matmul-rank": ("matmul-rank-", lambda c: render_matmul_rank(c, *ints(c, "matmul-rank-"))),
    "book-ramsey": ("book-ramsey-", lambda c: render_book_ramsey(c, *ints(c, "book-ramsey-"))),
    "van-der-waerden": ("van-der-waerden-", lambda c: render_van_der_waerden(c, *ints(c, "van-der-waerden-"))),
    "cage": ("cage-", lambda c: render_cage(c, *ints(c, "cage-"))),
    "degree-diameter": ("degree-diameter-", lambda c: render_degree_diameter(c, *ints(c, "degree-diameter-"))),
    "circle-in-equilateral": ("circle-in-equilateral-", lambda c: render_circle_in_equilateral(c, *ints(c, "circle-in-equilateral-"))),
    "circle-in-circle": ("circle-in-circle-", lambda c: render_circle_in_circle(c, *ints(c, "circle-in-circle-"))),
    "circle-in-square": ("circle-in-square-", lambda c: render_circle_in_square(c, *ints(c, "circle-in-square-"))),
    "disk-covering": ("disk-covering-", lambda c: render_disk_covering(c, *ints(c, "disk-covering-"))),
    "square-packing": ("square-packing-in-square-", lambda c: render_square_packing(c, *ints(c, "square-packing-in-square-"))),
    "kissing-number": ("kissing-number-", lambda c: render_kissing_number(c, *ints(c, "kissing-number-"))),
    "sphere-packing": ("sphere-packing-", lambda c: render_sphere_packing(c, *ints(c, "sphere-packing-"))),
    "minimal-superpermutation": ("minimal-superpermutation-", lambda c: render_superpermutation(c, *ints(c, "minimal-superpermutation-"))),
    "stamp-folding": ("stamp-folding-", lambda c: render_stamp_folding(c, *ints(c, "stamp-folding-"))),
    "affine-line-arrangements": ("affine-line-arrangements-", lambda c: render_line_arrangements(c, *ints(c, "affine-line-arrangements-"), general=False)),
    "affine-line-arrangements-general-position": ("affine-line-arrangements-general-position-", lambda c: render_line_arrangements(c, *ints(c, "affine-line-arrangements-general-position-"), general=True)),
    "map-folding": ("map-folding-", lambda c: render_map_folding(c, *ints(c, "map-folding-"))),
    "busy-beaver-shift": ("busy-beaver-shift-", lambda c: render_busy_beaver(c, "shift", *ints(c, "busy-beaver-shift-"))),
    "busy-beaver-ones": ("busy-beaver-ones-", lambda c: render_busy_beaver(c, "ones", *ints(c, "busy-beaver-ones-"))),
    "multicolor-ramsey-triangle": ("multicolor-ramsey-triangle-", lambda c: render_multicolor_ramsey(c, *ints(c, "multicolor-ramsey-triangle-"))),
    "schur": ("schur-", lambda c: render_schur(c, *ints(c, "schur-"), weak=False)),
    "weak-schur": ("weak-schur-", lambda c: render_schur(c, *ints(c, "weak-schur-"), weak=True)),
    "golomb-ruler": ("golomb-ruler-", lambda c: render_golomb_ruler(c, *ints(c, "golomb-ruler-"))),
    "sorting-network-size": ("sorting-network-size-", lambda c: render_sorting_network(c, *ints(c, "sorting-network-size-"), metric="size")),
    "sorting-network-depth": ("sorting-network-depth-", lambda c: render_sorting_network(c, *ints(c, "sorting-network-depth-"), metric="depth")),
    "snake-in-the-box": ("snake-in-the-box-", lambda c: render_snake(c, *ints(c, "snake-in-the-box-"), coil=False)),
    "coil-in-the-box": ("coil-in-the-box-", lambda c: render_snake(c, *ints(c, "coil-in-the-box-"), coil=True)),
    "cap-set": ("cap-set-", lambda c: render_cap_set(c, *ints(c, "cap-set-"))),
    "no-three-in-line": ("no-three-in-line-", lambda c: render_no_three_in_line(c, *ints(c, "no-three-in-line-"))),
    "isosceles-set": ("isosceles-set-", lambda c: render_isosceles_set(c, *ints(c, "isosceles-set-"))),
    "rectilinear-crossing": ("rectilinear-crossing-", lambda c: render_rectilinear_crossing(c, *ints(c, "rectilinear-crossing-"))),
    "chromatic-number-space": ("chromatic-number-space-", lambda c: render_chromatic_space(c, *ints(c, "chromatic-number-space-"))),
    "debruijn-newman": ("debruijn-newman", render_debruijn_newman),
    "heilbronn-square": ("heilbronn-square-", lambda c: render_heilbronn(c, *ints(c, "heilbronn-square-"), region="square")),
    "heilbronn-triangle": ("heilbronn-triangle-", lambda c: render_heilbronn(c, *ints(c, "heilbronn-triangle-"), region="triangle")),
    "tammes": ("tammes-", lambda c: render_tammes(c, *ints(c, "tammes-"))),
    "spherical-covering": ("spherical-covering-", lambda c: render_spherical_covering(c, *ints(c, "spherical-covering-"))),
    "moving-sofa": ("moving-sofa", render_moving_sofa),
    "lebesgue-universal-cover": ("lebesgue-universal-cover", render_lebesgue_cover),
    "moser-worm": ("moser-worm", render_moser_worm),
    "minimum-overlap": ("minimum-overlap", render_minimum_overlap),
    "equiangular-lines": ("equiangular-lines-", lambda c: render_equiangular_lines(c, *ints(c, "equiangular-lines-"))),
    "unit-distance": ("unit-distance-", lambda c: render_unit_distance(c, *ints(c, "unit-distance-"))),
    "binary-code": ("binary-code-", lambda c: render_binary_code(c, *ints(c, "binary-code-"))),
    "covering-code": ("covering-code-", lambda c: render_covering_code(c, *ints(c, "covering-code-"))),
    "covering-design": ("covering-design-", lambda c: render_covering_design(c, *ints(c, "covering-design-"))),
    "binary-nonoverlapping-code": ("binary-nonoverlapping-code-", lambda c: render_nonoverlapping_code(c, *ints(c, "binary-nonoverlapping-code-"))),
    "zarankiewicz": ("zarankiewicz-", lambda c: render_zarankiewicz(c, *ints(c, "zarankiewicz-"))),
    "hadamard-maxdet": ("hadamard-maxdet-", lambda c: render_hadamard_maxdet(c, *ints(c, "hadamard-maxdet-"))),
    "ramsey-multiplicity": ("ramsey-multiplicity-", lambda c: render_ramsey_multiplicity(c, *ints(c, "ramsey-multiplicity-"))),
    "autoconvolution-supremum": ("autoconvolution-supremum", lambda c: render_autoconvolution(c, signed=False)),
    "signed-autoconvolution-supremum": ("signed-autoconvolution-supremum", lambda c: render_autoconvolution(c, signed=True)),
    "barnard-steinerberger": ("barnard-steinerberger", render_barnard_steinerberger),
}


def generate(families: Sequence[str]) -> list[str]:
    """Render every constant these families can draw. Returns the files."""
    with open("_data/constants.yml") as file:
        constant_ids = list(yaml.safe_load(file))
    os.makedirs(GENERATED_IMAGES_DIR, exist_ok=True)
    written = []
    for family in families:
        prefix, render = FAMILIES[family]
        for constant_id in constant_ids:
            # A family's constants, or the constant itself for a family of one
            if constant_id != prefix and not (constant_id.startswith(prefix) and constant_id[len(prefix):].replace("-", "").isdigit()):
                continue
            svg = render(constant_id)
            if svg is None:
                continue
            filename = f"{constant_id}.svg"
            pathlib.Path(GENERATED_IMAGES_DIR, filename).write_text(svg.render())
            written.append(filename)
    print(f"Wrote {len(written)} images to {GENERATED_IMAGES_DIR}/")
    return written


def data_uri(path: str) -> str:
    types = {".svg": "image/svg+xml", ".png": "image/png", ".gif": "image/gif", ".jpg": "image/jpeg", ".jpeg": "image/jpeg"}
    data = base64.b64encode(pathlib.Path(path).read_bytes()).decode()
    return f"data:{types[os.path.splitext(path)[1].lower()]};base64,{data}"


def write_sheet(filenames: Sequence[str], output: str) -> None:
    """A self-contained HTML page showing each generated image next to the
    image the constant uses now, with file sizes."""
    with open("_data/constants.yml") as file:
        constants = yaml.safe_load(file)
    rows = []
    for filename in sorted(filenames, key=lambda f: [(0, int(x), "") if x.isdigit() else (1, 0, x) for x in f[:-4].split("-")]):
        constant_id = filename[:-4]
        generated = os.path.join(GENERATED_IMAGES_DIR, filename)
        current = (constants[constant_id].get("image") or {}).get("path", "").lstrip("/")
        if current == generated:
            status, current_cell = "in use", "<td class='none'>using generated</td>"
        elif current:
            status = "replace?"
            current_cell = (f"<td><img src='{data_uri(current)}'><div>{os.path.getsize(current):,} bytes</div></td>")
        else:
            status, current_cell = "new", "<td class='none'>none</td>"
        rows.append(f"<tr><th>{constant_id}<div>{status}</div></th>"
                    f"<td><img src='{data_uri(generated)}'><div>{os.path.getsize(generated):,} bytes</div></td>{current_cell}</tr>")
    page = f"""<!doctype html>
<html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Generated images</title>
<style>
body {{ font-family: system-ui, sans-serif; margin: 16px; background: #fff; color: #212529; }}
table {{ border-collapse: collapse; }}
th, td {{ border-bottom: 1px solid #dee2e6; padding: 12px; vertical-align: middle; text-align: center; }}
th {{ text-align: left; font-weight: 600; white-space: nowrap; }}
th div, td div {{ font-weight: normal; color: #6c757d; font-size: 0.85em; margin-top: 4px; }}
img {{ max-height: 300px; max-width: min(640px, 70vw); }}
.none {{ color: #adb5bd; }}
</style></head><body>
<h1>Generated images</h1>
<table><tr><th>Constant</th><th>Generated</th><th>Current</th></tr>
{''.join(rows)}
</table></body></html>
"""
    pathlib.Path(output).write_text(page)
    print(f"Wrote {output}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("families", nargs="*", help=f"families to draw (default: all): {', '.join(FAMILIES)}")
    parser.add_argument("--sheet", help="also write an HTML page comparing the images to the current ones")
    args = parser.parse_args()
    unknown = set(args.families) - set(FAMILIES)
    if unknown:
        parser.error(f"unknown families: {', '.join(sorted(unknown))}")
    written = generate(args.families or list(FAMILIES))
    if args.sheet:
        write_sheet(written, args.sheet)


if __name__ == "__main__":
    main()
