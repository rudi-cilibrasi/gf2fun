"""Look up a quartic companion from the (6,246) Seroussi octic incidence.

quartic_log(mask, pencil) returns log_W0 N(P(x)) modulo the cofactor C,
or None when none of the three catalogues supplies an individual logarithm.
The four coefficients use ten bits each, constant first, with a monic top bit.
The caller supplies a Pencil from check_1229_seroussi_quartic_root_lines.

Three actual octic companions are exercised by running PYTHONPATH=scripts python
-m doctest on this file from the repository root.
The known quartic occurs with octic 0x1866b42d9125ec723c163. The other two
occur with octics 0x113f0856acd9edcbb0e50 and 0x1fe3801763883e6ccd627.

>>> from check_1229_seroussi_quartic_root_lines import Pencil
>>> pencil = Pencil()
>>> e = quartic_log(0x131727658d0, pencil)
>>> sha256(e.to_bytes(118, 'little')).hexdigest()
'8075467b928302507c4140436af9293baf05fb820b163cc247045603249bda51'
>>> quartic_log(0x13ac1468e30, pencil) is None
True
>>> quartic_log(0x100159a94a5, pencil) is None
True
"""

from functools import cache
import gzip
from hashlib import file_digest, sha256
from operator import index

import numpy as np

from check_1229_height_two_norm_pairs import load_json, require
from check_1229_height_two_place_halves import unpack
from check_1229_seroussi_cubic_fibre_system import read_record
from check_1229_seroussi_eleven_circle_logs import logarithms, search
from check_1229_seroussi_real_compact_catalogue import lookup_result
from check_factor_base import DATA
from recover_1229_seroussi_quartic_logs import decode_archive


@cache
def _sorted_pencil_masks():
    """Keep only the sorted masks and their original columns until the first hit."""
    system = read_record(repaired=True)
    raw = gzip.decompress(
        (DATA / "degree-1229-seroussi-all-quartic-masks.bin.gz").read_bytes()
    )
    require(
        len(raw) == 8 * system["unknown"]
        and sha256(raw).hexdigest() == system["square_sha256"]["masks"],
        "incorrect pencil masks",
    )
    masks = np.frombuffer(raw, dtype="<u8")
    columns = np.argsort(masks)
    return masks[columns], columns


@cache
def _pencil_logs():
    receipt = load_json("degree-1229-seroussi-all-quartic-orders.json")
    path = DATA / receipt["logs_file"]
    with gzip.open(path, "rb") as stream:
        require(
            file_digest(stream, "sha256").hexdigest() == receipt["logs_sha256"],
            "incorrect quartic logarithm archive",
        )
    return decode_archive(path, b"SCFA", len(_sorted_pencil_masks()[0]))


def quartic_log(mask, pencil):
    """Return an individual cofactor logarithm, or None for an uncovered mask."""
    mask = index(mask)
    if mask >> 40 != 1:
        return None

    masks, columns = _sorted_pencil_masks()
    place = masks.searchsorted(mask)
    if place < len(masks) and masks[place] == mask:
        return _pencil_logs()[columns[place]]

    if not unpack(mask, pencil.ring, pencil.sc).is_irreducible():
        return None
    batch = np.array([(mask, 1)], dtype=[("mask", "<u8"), ("weight", "<i8")])
    rows = search(batch, pencil.ring, pencil.sc, pencil.table, pencil.field.inverses)
    if rows:
        # Each parametrization of a scalar circle, or the translation-fixed
        # identity, determines the individual quartic logarithm on its own.
        return int(logarithms(rows[:1])[0])

    record = lookup_result(
        mask,
        load_json("degree-1229-seroussi-real-compact-catalogue.json"),
        field=(pencil.ring, pencil.sc),
    )
    if record is None or record["target_factors"] != [hex(mask)]:
        return None
    return int(record["cofactor_log"])
