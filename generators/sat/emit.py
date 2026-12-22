"""Emit the data checked by Sat.Atlas and Sat.Routing."""
from layout import pack
from index import index
from table import ids, jobs


def literal(value):
    if value.bit_length() <= 512:
        return hex(value)
    raw = value.to_bytes((value.bit_length()+7)//8, "little")
    text = "".join(f"{int.from_bytes(raw[j:j+16], 'little'):039d}" for j in range(0, len(raw), 16))
    return f'(satLimbs% "{text}")'


def struct(name, kind, fields):
    return f"def {name} : {kind} where\n" + "".join(
        f"  {key} := {literal(value)}\n" for key, value in fields.items()) + "\n"


def atlas(page, name):
    layout = page.layout
    a, b, buckets, size, delta, positions = index(layout.locations())
    return struct(name, "Atlas", dict(
        groups=len(layout.batches), offsets=pack(layout.offsets, 16),
        keys=pack((k.code() for k in layout.keys), 32),
        mulA=a, mulB=b, buckets=buckets, size=size, delta=delta,
        positions=positions, poolSize=page.n+1 if page.block else 0))


def routing(layout, next_layout, name):
    starts, sites = layout.sites(next_layout)
    columns, picks = ids(layout)
    holes = [pack((int(x == 0) for x in sites[p:p+4*(g.j+1)]), 1)
             for p, g in zip(starts, layout.seeds)]
    return struct(name, "Routing", dict(
        n=layout.n, bits=640 if layout.first else 512, size=len(starts),
        seeds=pack((g.key(0).code() for g in layout.seeds), 32),
        starts=pack(starts, 24), sites=pack(sites, 16), holes=pack(holes, 128),
        columns=columns, picks=picks, batches=pack(jobs(layout), 704)))


def rates(path, n, bits=224):
    cells = {}
    with path.open(encoding="ascii") as stream:
        for line in stream:
            k, e, l, i, o, t, *values = map(int, line.split())
            d = e+l
            if k+d > n or len(values) != k+d+1 or t not in (0, 1, 2):
                raise ValueError("invalid matrix dimensions")
            for s, v in enumerate(values):
                q = (2*o+int(t != 0))*(k+d+1)+s
                key = i, k, d, e, q
                cells[key] = cells.get(key, 0) + v
    # Keep shifts local to a single degree. Reducing every cell against a
    # single large integer retains a full-size intermediate for each shift.
    lines = ["def block : Bool → ℕ → ℕ → ℕ"]
    for i in range(2):
        for k in range(n+1):
            for d in range(min(10,n-k)+1):
                values = (cells.get((i,k,d,e,q),0)
                          for e in range(d+1) for q in range(4*(k+d+1)))
                word = pack(values,bits)
                if word:
                    lines.append(f"  | {str(bool(i)).lower()}, {k}, {d} => {literal(word)}")
    lines.append("  | _, _, _ => 0")
    lines.append(f"""
def proposed : ChannelRows := fun i k d e q =>
  _root_.Uniform2754.DirectKernel.slice {bits} (e*(4*(k+d+1))+q) (block i k d)
""")
    return "\n".join(lines)
