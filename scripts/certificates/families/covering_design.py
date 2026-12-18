"""Covering designs: the fewest k-element subsets (blocks) of a v-element set
such that every t-element subset lies in at least one block."""

import itertools
import math
import re
from typing import Any, Mapping

import numpy as np

from ..errors import CertificateError
from ..family import Family
from ..witness import read_witness_data

# The largest v: t-subsets are held as bitmasks in 64-bit integers
MAX_POINTS = 62
# The most t-subsets of blocks enumerated, counted with repetition
MAX_SUBSETS = 100_000_000


def covering_design_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.CoveringDesign.{name}", [params['v'], params['k'], params['t'], value]


def read_blocks(data: str, v: int, k: int) -> np.ndarray:
    """Parse blocks, one per line, each k distinct points from 1 to v
    separated by whitespace, into an array of shape (number of blocks, k) of
    points from 0 to v - 1."""
    lines = [line for line in data.splitlines() if line.strip()]
    out = np.empty((len(lines), k), dtype=np.int64)
    for i, line in enumerate(lines):
        fields = line.split()
        if len(fields) != k or not all(f.isdigit() for f in fields):
            raise CertificateError(f"Each block must be {k} points from 1 to {v}, not {line.strip()[:60]!r}")
        points = [int(f) for f in fields]
        if not all(1 <= p <= v for p in points) or len(set(points)) != k:
            raise CertificateError(f"Each block must be {k} distinct points from 1 to {v}, not {line.strip()[:60]!r}")
        out[i] = [p - 1 for p in points]
    return out


def covering_design_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """C(v, k, t) <= value is witnessed by value distinct blocks of k points
    from 1 to v such that every t-subset of the v points lies in one of them.

    Every t-subset of a block is a t-subset of the points, so the blocks cover
    every t-subset exactly when their t-subsets, as bitmasks, take all
    binomial(v, t) values.
    """
    if bound != "upper":
        raise CertificateError("Covering design witnesses can only certify upper bounds")
    witness = cert["witness"]
    if witness.get("format") != "blocks":
        raise CertificateError("Covering design witnesses must use format: blocks")
    v, k, t = params["v"], params["k"], params["t"]
    if not 1 <= v <= MAX_POINTS:
        raise CertificateError(f"Covering designs must have from 1 to {MAX_POINTS} points")
    if not 0 <= t <= k <= v:
        raise CertificateError("Covering designs need t <= k <= v")
    blocks = read_blocks(read_witness_data(cert), v, k)
    if blocks.shape[0] != value:
        raise CertificateError(f"Witness has {blocks.shape[0]} blocks, not {value}")
    masks = np.bitwise_or.reduce(np.left_shift(np.int64(1), blocks), axis=1) if k else np.zeros(value, dtype=np.int64)
    if np.unique(masks).shape[0] != value:
        raise CertificateError("Blocks aren't distinct")
    if value * math.comb(k, t) > MAX_SUBSETS:
        raise CertificateError(f"The blocks have more than {MAX_SUBSETS} t-subsets to check")
    combos = np.array(list(itertools.combinations(range(k), t)), dtype=np.int64).reshape(-1, t)
    if t == 0:
        covered = 1 if value else 0
    else:
        # The t-subsets of each block, as bitmasks of their points
        subsets = np.bitwise_or.reduce(np.left_shift(np.int64(1), blocks[:, combos]), axis=2)
        covered = np.unique(subsets).shape[0]
    needed = math.comb(v, t)
    if covered != needed:
        missing = next(T for T in itertools.combinations(range(v), t)
                       if not any(set(T) <= set(b) for b in blocks.tolist()))
        raise CertificateError(f"The blocks cover {covered} of the {needed} {t}-subsets, missing "
                               f"{{{', '.join(str(p + 1) for p in missing)}}}")


FAMILIES = {
    "covering-design": Family(
        id_pattern=re.compile(r"covering-design-(?P<v>\d+)-(?P<k>\d+)-(?P<t>\d+)"),
        lean_module="LeapsInBounds.Statements.CoveringDesign",
        lean_statement=covering_design_lean_statement,
        check_witness=covering_design_check_witness,
        witness_bound="upper",
    ),
}
