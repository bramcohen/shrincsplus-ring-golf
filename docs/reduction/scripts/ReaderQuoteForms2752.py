"""Recreate the 18 sets of direction checks and their downstream certificates."""
import base64
from hashlib import sha256
import re
import subprocess

assert __debug__


def source(name):
    return subprocess.check_output([
        "git","show",f"b24ab5a60:src/Uniform2752Retained{name}.lean"
    ],text=True)


def direction(e,j,t,p,h,l):
    name = f"{e}_{j}_{t}"
    expr = f"(rates {e} {j} {str(bool(t)).lower()}).sharedQuote {j}"
    return f"""theorem upper{name} :
    {expr} true {e} =
      {h} := by decide +kernel

theorem lower{name} :
    (if ({e} : ℕ) = 1 then 0 else {expr} false {p}) =
      {l} := by decide +kernel

"""


def certify(e,j,t):
    name = f"{e}_{j}_{t}"
    return f"""theorem certificate{name} : Certified {e} {j} {str(bool(t)).lower()} := by
  refine from_checked upper{name} lower{name} ?_ ?_ ?_
  · decide +kernel
  · unfold Raw.Valid
    decide +kernel
  · decide +kernel

"""


def bucket(e):
    out = f"""theorem bucket{e} (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    Certified {e} j b := by
  interval_cases j <;> cases b
"""
    for j in range(36):
        for t in range(2):
            if t and j < 4:
                term = f"False.elim ((show ¬ supported 1 {j} true by unfold supported; decide) hb)"
            else:
                term = f"certificate{e}_{j}_{t}"
            out += f"  · exact {term}\n"
    return out+"\n"


ends = [1,2,3,4,5,8,13,20,33]
keys = [(e,j,t) for e in ends for j in range(36) for t in range(1+(j>=4))]
prev = dict(zip(ends,[0]+ends[:-1],strict=True))
blobs = []
total = 0
for i in range(18):
    s = source(f"Arithmetic{i+1:02}")
    body = s[s.index("theorem upper"):s.index("end Short2755")]
    total += len(body.encode())
    values = [int(x) for x in re.findall(r" (\d+) := by decide \+kernel",body)]
    assert len(values)==68 and max(values)<2**264
    blob = base64.b85encode(b"".join(v.to_bytes(33,"little") for v in values))
    blobs.append(blob)
    buf = base64.b85decode(blob)
    it = iter(int.from_bytes(buf[k:k+33],"little") for k in range(0,len(buf),33))
    rebuilt = "".join(direction(e,j,t,prev[e],next(it),next(it))
                      for e,j,t in keys[34*i:34*(i+1)])
    assert rebuilt == body and next(it,None) is None
concrete = source("Concrete")
proofs = "".join(certify(*key) for key in keys)
cases = "".join(bucket(e) for e in ends)
assert proofs+cases == concrete[concrete.index("theorem certificate1_0_0"):concrete.index("theorem all (e")]
payload = b"\n".join(blobs)+b"\n"
assert b'"' not in payload and b'\\' not in payload
print(total,len(proofs.encode()),len(cases.encode()),len(payload),sha256(payload).hexdigest())
