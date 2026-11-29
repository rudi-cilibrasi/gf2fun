"""Resume the unchanged scalar operator and also record the signed quartic functional."""

from pathlib import Path
import json, os, struct, sys, time
import recover as c

np, cp, N, d, q = c.np, c.cp, c.N, c.d, c.q
run = c.run
operator = cp.RawKernel(
    r"""
extern "C" __global__ void quartic(const unsigned* v,const int* index,const int* scale,int n,long long* out,int j){
 int lane=threadIdx.x%32,group=threadIdx.x/32,k=32*blockIdx.y+lane;
 long long s=0;
 if(k<43)for(int i=group;i<n;i+=8)s+=(long long)scale[i]*v[43*index[i]+k];
 __shared__ long long shared[256];shared[threadIdx.x]=s;__syncthreads();
 if(!group && k<43){s=0;for(int g=0;g<8;g++)s+=shared[32*g+lane];out[43*j+k]=s;}
}
""",
    "quartic",
)
terms = json.loads((run / "target.json").read_text())
ids, co = np.array(terms, dtype="i4").T.copy()
index = cp.asarray(ids)
scale = cp.asarray(co)
local = cp.empty((c.batch, d), "i8")


def target(a, k):
    operator((1, 2), (256,), (a, index, scale, np.int32(len(ids)), local, np.int32(k)))


target(c.old, 0)
expect = sum(c.take(c.cpu, i) * int(z) for i, z in terms) % c.C
assert c.projection(local[:1].get()) == [expect]
c.project_test()
meta = run / "target-window.json"
raw = run / "target-moments.bin"
j = 0
if c.state.exists():
    with np.load(c.state) as ck:
        j = int(ck["j"])
        assert str(ck["kind"]) == "moments"
        c.old.set(ck["value"])
else:
    c.old.fill(0)
    c.old[N - 1, 0] = c.diag0
start_requested = 34816
if not meta.exists():
    assert j <= start_requested
    p = meta.with_suffix(".tmp")
    with p.open("w") as fp:
        json.dump({"start": start_requested, "count": N}, fp)
        fp.flush()
        os.fsync(fp.fileno())
    os.replace(p, meta)
window = json.loads(meta.read_text())
j0 = window["start"]
assert j0 == start_requested and window["count"] == N
a, b = c.old, c.now
b.fill(0)
with (
    c.raw.open("r+b" if c.raw.exists() else "w+b") as f,
    raw.open("r+b" if raw.exists() else "w+b") as t,
):
    if not j and f.seek(0, 2) == 0:
        f.write(struct.pack("<II", N, 2 * N))
    f.seek(0)
    size = 8 + 120 * j
    assert f.read(8) == struct.pack("<II", N, 2 * N) and f.seek(0, 2) >= size
    f.truncate(size)
    f.seek(0, 2)
    size = 120 * min(N, max(0, j - j0))
    assert t.seek(0, 2) >= size
    t.truncate(size)
    t.seek(0, 2)
    print(
        "recording target companions at offset",
        j0,
        "through",
        j0 + N - 1,
        "resuming scalar at",
        j,
        flush=True,
    )
    start = j
    tm = time.monotonic()
    stop = int(os.environ.get("RADON_STOP_AT", 2 * N))
    assert stop == 2 * N or (j <= stop <= 2 * N and stop % c.batch == 0)
    while j < stop:
        cnt = min(c.batch, stop - j)
        first = max(0, min(cnt, j0 - j))
        last = max(0, min(cnt, j0 + N - j))
        tcnt = last - first
        for k in range(cnt):
            c.emit(a, k)
            if first <= k < last:
                target(a, k - first)
            c.step(a, b)
            a, b = b, a
        vals = c.projection(c.records[:cnt].get())
        if not j:
            assert vals[0] == c.diag0 * int(c.u0[-1]) % c.C
        f.write(b"".join(v.to_bytes(120, "little") for v in vals))
        f.flush()
        os.fsync(f.fileno())
        if tcnt:
            vals = c.projection(local[:tcnt].get())
            t.write(b"".join(v.to_bytes(120, "little") for v in vals))
            t.flush()
            os.fsync(t.fileno())
        j += cnt
        c.persist(c.state, "moments", j, a)
        print(
            time.strftime("%Y-%m-%d %H:%M:%S"),
            j,
            2 * N,
            round((time.monotonic() - tm) / (j - start), 5),
            "s/moment; target",
            min(N, max(0, j - j0)),
            flush=True,
        )
