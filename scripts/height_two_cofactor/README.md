# Reconstruct the height-two cofactor calculation

This calculation recovers 524,800 normalized linear-norm logarithms in the height-two model $(u,v)=(6,246)$ of degree 1,229. The modulus $C$ is the 943-bit unfactored cofactor defined in `scripts/check_degree_1229.py`. The full-rank certificate and the individual exponent of the Seroussi quartic can be checked independently of the full vector recovery. The prime-36,871 calibration is archived in `data/degree-1229-height-two-radon-36871.bin.gz`.

## Use the published cofactor table

The [compact archive](../../data/degree-1229-height-two-cofactor.h2log) stores all 524,800 exponents in 24,198,260 bytes. In trace–norm label order, entry $e_t$ satisfies $W_t^K=(W_0^K)^{e_t}$, where $K=(2^{1229}-1)/C$. The [receipt](../../data/degree-1229-height-two-cofactor.json) gives the packed and decoded hashes and the exact index counts.

From the repository root, the following CPU command checks the normalized archive, all 262,656 pullbacks and all 698,021 split-circle equations. It exports the exact order of every norm.

```sh
uv run --no-project --with numpy --with sympy --with python-flint==0.9.0 \
  python scripts/check_1229_height_two_primary_orders.py \
  --cofactor data/degree-1229-height-two-cofactor.h2log --export /tmp/height-two-orders.csv.gz
```

To independently check every exponent by field powering, add `--backend /path/to/norm-bank`, using the executable built from [the NTL generator](../check_1229_height_two_norm_pairs.cpp). In Python, `cofactor_exponents(path)` from [the order verifier](../check_1229_height_two_primary_orders.py) returns the 524,800 canonical residues.

## Run from a clean checkout

Use Linux, a CUDA 12-compatible NVIDIA GPU, a C++17 compiler and the NTL development library. The full solve also uses FLINT's polynomial arithmetic on the CPU. From the repository root, choose a persistent directory with at least 1 GiB free beyond the software environment.

```sh
work="$PWD/.lake/height-two-cofactor"
mkdir -p "$work"
uv venv "$work/venv"
uv pip install --python "$work/venv/bin/python" numpy sympy python-flint==0.9.0 \
    cupy-cuda12x==14.2.0 nvidia-cuda-nvrtc-cu12==12.9.86 nvidia-cuda-runtime-cu12==12.9.79
export PATH="$work/venv/bin:$PATH"
runner="$PWD/scripts/height_two_cofactor/run.sh"
"$runner" prepare "$work"
"$runner" control "$work"
"$runner" solve "$work"
```

`prepare` reconstructs the selected operator, field inclusion, first-prime calibration and 1,027-entry target from the public certificates. It verifies the SHA-256 of each input against the production run. The matrix ordering uses NumPy PCG64 seeds 660643 for row selection and diagonal scaling and 137 for scalar projection. The independent CPU control checks 262,656 pullbacks, 698,021 split circles and the Seroussi quartic exponent 27,433 modulo 36,871 by original-field exponentiation.

For a job independent of a login session, the last command can run as a user service on a system with a persistent user manager.

```sh
systemd-run --user --unit=gf2-radon-independent --property=WorkingDirectory="$PWD" \
    --property=StandardOutput=append:"$work/run.log" --property=StandardError=inherit \
    --setenv=PATH="$PATH" "$runner" solve "$work"
"$runner" status "$work"
```

Rerun `solve` on the same directory after interruption. An exclusive lock protects the pipeline. Every 1,024 moments the writer flushes both streams before atomically replacing the vector checkpoint. A restart discards any uncommitted tails. The inverse-Horner pass has its own checkpoint. For a bounded GPU calibration, use `RADON_STOP_AT=1024 "$runner" moments "$work"` in a fresh workspace, followed by `status`. The latter checks the first 1,024 full-cofactor moments and, once available, the first 1,024 quartic moments against separate production digests.

## Sharing the scalar logarithms

After verification writes `cofactor/C-logs`, this CPU command produces a 24,198,260-byte archive. The encoder reconstructs all 524,800 entries and compares them with its input before writing the archive. The order and descent verifiers accept the resulting file through `--cofactor`.

```sh
python scripts/check_1229_height_two_translation_compression.py --modulus C --dense-width 120 \
    --encode "$work/cofactor/C-logs" --output "$work/cofactor/degree-1229-height-two-cofactor.h2log"
```

## Certificates

From the repository root, the quartic's cofactor exponent and all four known prime-index tests can be checked with NTL, python-flint, NumPy and SymPy on a CPU. This command uses the compact tracked receipt and the original field parameters.

```sh
c++ -O3 -std=c++17 scripts/check_1229_height_two_anchor_order.cpp -lntl -o "$work/anchor-order"
python scripts/check_1229_height_two_anchor_order.py "$work/anchor-order" \
    --quartic-receipt data/degree-1229-height-two-quartic-cofactor.json
```

To verify the matrix rank, first generate the complete scalar stream and inverse coefficients with the production commands above. The following CPU command regenerates the full Padé witness, reusing any smaller checkpoint in the workspace, and checks all 524,800 inverse coefficients and both determinants. To reuse an existing full-dimensional witness, append `--pade PATH`. [Rank and determinant receipt](../../data/degree-1229-height-two-cofactor-rank.json)

```sh
python scripts/height_two_cofactor/check_rank.py "$work" --threads 3
```

The scalar stream `cofactor/moments.bin` begins with the little-endian uint32 pair (524800,1049600) and has one 120-byte little-endian canonical residue per moment. The independent quartic projection uses the 524,800 consecutive vectors starting at index 34,816. Its stream `target-moments.bin` contains the same fixed-width residues without a header. The production RTX 3060 initially took approximately 17–19 ms per moment. At that rate the scalar phase uses approximately 5–5.5 hours and inverse-Horner approximately 2.5–2.8 hours. The intervening FLINT half-GCD also consumes CPU time.

`phase2_minpoly.py --certify-rank` checks the degree, unit determinant and unit constant required for scalar inversion over $\mathbb Z/C\mathbb Z$. The shifted quartic inverse uses $F=P/P(0)$, $a=1/F\bmod X^{34817}$, and weights from $(1-Fa)/X^{34817}$. Original-field verification precedes `early-quartic.json`. The full inverse must satisfy the chosen 524,800 equations and normalize the anchor to one before the driver writes `logs-C.npz`. `verify` rechecks all split circles and pullbacks independently using NTL integers, then verifies 14 binary-field powers for the six additional cubic or quartic factors, their complete solved blocks and both joint products. Final receipts are `verified-quartic.json` and `verified-period-factors.json` under `cofactor/`.

### Reuse the first half of the scalar stream

Once the writer has committed 524,800 scalar moments, these CPU commands build and independently verify a Padé checkpoint while the GPU collects the remaining moments. The final recurrence solver automatically reads the adjacent checkpoint. It verifies the complete recurrence and recomputes from all the moments if the checkpoint fails.

```sh
seq="$work/cofactor/moments.bin"
python scripts/height_two_cofactor/prefix.py "$seq" --dimension 262400 --threads 3
python scripts/height_two_cofactor/prefix.py "$seq" --dimension 262400 --threads 3 --check
```

A longer prefix can reuse the saved rows. For example, after 638,976 moments are committed, the commands below extend the checkpoint to dimension 319,488 and verify the result. Replacement is atomic, so the final solver can read the last completed checkpoint while an extension is running.

```sh
python scripts/height_two_cofactor/prefix.py "$seq" --dimension 319488 --threads 3 \
    --from-checkpoint "$seq.pade-prefix"
python scripts/height_two_cofactor/prefix.py "$seq" --dimension 319488 --threads 3 --check
```

The first production prefix, at dimension 262,400, has SHA-256 `83e3dd11619621705e37a3a5d5a5e8dd9dddc490056492eba83da99182d44b7c` over its moment bytes, excluding the header. The generated `moments.bin.pade-prefix` is 62,976,164 bytes with SHA-256 `c5348891d7933bb1cf2018fb6c35780ab457f89109656aeb15009f0017341eaa`. It certifies two invertible 262,400-by-262,400 Hankel matrices modulo the cofactor. The rank required for the full solve is 524,800. [Proof](../../degree-1229-cofactor-krylov-prefix.tex)

The extended production prefix, at dimension 319,488, has moment SHA-256 `5658a241dd3d7374deb82cf0bb27ae5db3318f1af449ed63e8f5cd42d8039f3f`. Its 76,677,284-byte checkpoint has SHA-256 `d1eaf1b6b34e3c5ea0448263a41de87554496d2e116338dff7a5d298ace1e5f9`.

The third prefix certifies dimension 393,216 from 786,432 moments. Use the same extension and check commands with `--dimension 393216`. The moment SHA-256 is `741ffcb0b63ee3a93a4169063b6493220eb80c90c5c9807d9bcc0c84bed7f204`. The 94,372,004-byte checkpoint has SHA-256 `9895395bd7584b3b7c6440f45603ca59a961630d75e5eff5da146c7d941b3bbd`.

At dimension 458,752 the first 917,504 moments have SHA-256 `ec44629dc3709ef765c6b38572abd3b90b231f21a98822cff1842c035183bd8d`. The 110,100,644-byte checkpoint has SHA-256 `cd1b4d9c525940d11e83b2c3d8267df00fb75f0232ad68663ed4f8928b81c37a`. Use `--dimension 458752 --check` to verify both minors.

At dimension 503,808, the 1,007,616 moments have SHA-256 `8a8bc5ae65f7fa964ee5cc7d5e9e7da89f4d6bb8a8a86065f50d4646eff0bb24`. The 120,914,084-byte witness has SHA-256 `41b0fa57d516eb68279b0e44660646b6f20f25ecfcff776acecfa040451e9aac`.

At dimension 516,096, the 1,032,192 moments have SHA-256 `947bc3bf65534a6b3f9cdf1a95765ecfd724b70904fda8ccf79b939d70f0cb92`. The 123,863,204-byte witness has SHA-256 `c0a4679b3e81a9d75e6cab75a77f813388657178d9a374c86f7b190fd20f3a3e`.

The snapshot's original live job is `gf2-height-two-cofactor.service`, with workspace `.lake/1229-height-two-radon`. To query its committed state, use `scripts/height_two_cofactor/run.sh status .lake/1229-height-two-radon`. Fresh replays use the independent directory above.
