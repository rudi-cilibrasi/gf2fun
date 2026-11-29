"""Checkpointed height-two scalar Wiedemann over C, using the frozen checked operator."""

import fcntl, os, struct, sys, time
from workspace import WORKSPACE as w, SOURCE
from radon_gpu import cp, np, step, src, f, old, now, cpu, take, N, C, d, q, digits

run = w / "cofactor"
lock = (run / "lock").open("a")
fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
p = 36871
batch = 1024
stepper = step
raw = run / "moments.bin"
state = run / "state.npz"
diag0 = int(f["diag"][-1])
cw = cp.RawModule(code=src + (SOURCE / "cproject.cu").read_text())
dot = cw.get_function("project")
end = cw.get_function("finish")
u0 = np.random.default_rng(137).integers(0, p, N, "i4")
u = cp.asarray(u0)
B = 1024
pieces = cp.empty((B * 8, d), "u8")
records = cp.empty((batch, d), "u8")


def emit(a, j):
    dot((B, 2), (256,), (a, u, pieces))
    end((1, 2), (256,), (pieces, records, np.int32(B * 8), np.int32(j)))


def projection(nums):
    return [sum(int(x) << (22 * b) for b, x in enumerate(row)) % C for row in nums]


def persist(path, kind, j, view):
    tmp = path.with_suffix(".tmp")
    with tmp.open("wb") as fp:
        np.savez(fp, j=j, value=view.get(), kind=kind)
        fp.flush()
        os.fsync(fp.fileno())
    os.replace(tmp, path)
    fd = os.open(run, os.O_RDONLY)
    os.fsync(fd)
    os.close(fd)


def digits_of(x):
    return np.asarray([(x >> (22 * j)) & 4194303 for j in range(d)], "u4")


def project_test():
    emit(old, 0)
    exp = (
        sum(
            np.sum(cpu[:N, j].astype("u8") * u0.astype("u8"), dtype="u8").item()
            << (22 * j)
            for j in range(d)
        )
        % C
    )
    assert projection(records[:1].get()) == [exp]
    # Every single coefficient of each Walsh output is exact modulo 2^32-1:
    # the nonreal part has at most 1024 terms, each <2^22.
    print(
        "full 524800-entry projection matches an independent integer computation",
        flush=True,
    )


def phase3():
    coeff = run / "coefficients.bin"
    data = coeff.read_bytes()
    (n,) = struct.unpack_from("<I", data)
    assert n == N and len(data) == 4 + N * 120
    # phase2_minpoly stores inverses of the constant term times the negated remaining coefficients.
    c = [
        int.from_bytes(data[4 + 120 * j : 4 + 120 * (j + 1)], "little")
        for j in range(N)
    ]
    assert all(0 <= x < C for x in c)
    adds = np.array([digits_of(diag0 * x % C) for x in c], "u4")
    adds = cp.asarray(adds)
    inject = cp.RawKernel(
        src
        + """extern "C" __global__ void inject(U* a,const U* add,int j){
  int lane=threadIdx.x; int i=(N-1)*DIG;
  L x=a[i+lane]+(L)add[j*DIG+lane], y=lane<11?a[i+lane+32]+(L)add[j*DIG+lane+32]:0;
  normalize(x,y,lane); // 2*C < 2^(22*DIG) for this modulus.
  L ca=modulus[lane],cb=lane<11?modulus[lane+32]:0;
  unsigned bg=__ballot_sync(~0u,y>cb),bl=__ballot_sync(~0u,y<cb),ag=__ballot_sync(~0u,x>ca),al=__ballot_sync(~0u,x<ca);
  if(bg>bl||(bg==bl&&ag>=al)){x-=ca;y-=cb;normalize(x,y,lane);}
  a[i+lane]=x;if(lane<11)a[i+lane+32]=y;
 }""",
        "inject",
    )
    recover = run / "inverse.npz"
    j = N - 1
    a, b = old, now
    a.fill(0)
    b.fill(0)
    a[N - 1] = adds[j]
    if recover.exists():
        with np.load(recover) as ck:
            j = int(ck["j"])
            assert str(ck["kind"]) == "inverse"
            a.set(ck["value"])
    start = j
    tm = time.monotonic()
    while j:
        for _ in range(min(batch, j)):
            j -= 1
            stepper(a, b)
            a, b = b, a
            inject((1,), (32,), (a, adds, np.int32(j)))
        persist(recover, "inverse", j, a)
        print(
            time.strftime("%Y-%m-%d %H:%M:%S"),
            "inverse remaining",
            j,
            "of",
            N - 1,
            round((time.monotonic() - tm) / (start - j), 5),
            "s/step",
            flush=True,
        )
    stepper(a, b)
    rhs = cp.zeros_like(b)
    rhs[N - 1, 0] = diag0
    if not bool(cp.all(rhs == b).get()) or take(a[:1].get(), 0) != 1:
        raise ArithmeticError("failure in reconstructed inverse")
    persist(run / "logs-C.npz", "checked", N, a)
    print("all 524800 selected equations and anchor W0=1 verified over C", flush=True)


if __name__ == "__main__":
    phase3()
