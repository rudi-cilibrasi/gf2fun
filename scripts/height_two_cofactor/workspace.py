"""Paths for the production kernels and one independent calculation."""

import os
from pathlib import Path

SOURCE = Path(__file__).resolve().parent
SCRIPTS = SOURCE.parent
WORKSPACE = Path(
    os.environ.get("RADON_WORKSPACE", ".lake/height-two-cofactor")
).resolve()

if not __debug__:
    raise RuntimeError("Run the cofactor calculation with Python assertions enabled.")
