"""Cages: the fewest vertices of a k-regular graph of girth g."""

import re
from typing import Any, Mapping

import numpy as np

from ..errors import CertificateError
from ..family import Family
from ..graphs import (
    automorphism_orbits,
    decode_sparse6_edges,
    edge_keys,
    girth,
    is_automorphism,
    read_graph_edges,
    read_permutation,
)
from ..witness import witness_lines


def cage_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.Cage.{name}", [params['k'], params['g'], value]


def read_graph_with_automorphisms(cert: Mapping[str, Any]) -> tuple[int, np.ndarray, np.ndarray, np.ndarray]:
    """Read a sparse6 witness with automorphisms (see certificates/README.md):
    the graph on its first line, then one automorphism per line. Returns the
    number of vertices, arrays of edge ends, and one vertex in each orbit of
    the group the automorphisms generate. The lines are read as a stream, so
    the automorphisms needn't all fit in memory at once as text."""
    if cert["witness"].get("format") != "sparse6":
        raise CertificateError("A cage witness with automorphisms must use format: sparse6")
    lines = witness_lines(cert)
    n, u, v = decode_sparse6_edges(next(lines, ""))
    keys = edge_keys(n, u, v)
    count = 0

    def automorphisms():
        nonlocal count
        for line in lines:
            if not line.strip():
                continue
            count += 1
            images = read_permutation(line, n)
            if not is_automorphism(images, n, u, v, keys):
                raise CertificateError(f"Automorphism {count} doesn't map the edges of the graph onto themselves")
            yield images

    roots = automorphism_orbits(n, automorphisms())
    if not count:
        raise CertificateError("The witness says it gives automorphisms, but gives none")
    return n, u, v, roots


def cage_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """n(k,g) <= value is witnessed by a k-regular graph of girth g on value
    vertices. If the witness gives automorphisms of the graph, the girth is
    found by searching from one vertex in each orbit of the group they
    generate, rather than from every vertex."""
    with_automorphisms = cert["witness"].get("automorphisms", False)
    if not isinstance(with_automorphisms, bool):
        raise CertificateError("automorphisms must be true or false")
    if with_automorphisms:
        n, u, v, roots = read_graph_with_automorphisms(cert)
    else:
        (n, u, v), roots = read_graph_edges(cert), None
    if n != value:
        raise CertificateError(f"Graph has {n} vertices, but n(k,g) <= {value} needs {value}")
    if np.any(np.bincount(np.concatenate([u, v]), minlength=n) != params["k"]):
        raise CertificateError(f"Graph is not {params['k']}-regular")
    # Cycles longer than g aren't looked for, so a girth above g isn't found exactly
    found = girth(n, u, v, limit=params["g"], roots=roots)
    if found < params["g"]:
        raise CertificateError(f"Graph has girth {found}, not {params['g']}")
    if found > params["g"]:
        raise CertificateError(f"Graph has girth more than {params['g']}")


FAMILIES = {
    "cage": Family(
        id_pattern=re.compile(r"cage-(?P<k>\d+)-(?P<g>\d+)"),
        lean_module="LeapsInBounds.Statements.Cage",
        lean_statement=cage_lean_statement,
        check_witness=cage_check_witness,
        witness_bound="upper",
    ),
}
