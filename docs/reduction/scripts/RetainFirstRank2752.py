"""First-block rank words for the larger width-64 pieces at load six."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSixRank import group, kind


def name(k, e, l):
    return f"RetainFirstRank{k}{e}{l}62752"


def line(k, e, l):
    assert 4 <= k+e+l <= 6 and 0 <= e+l <= 5
    s = """import RetainFirstRank2752

namespace RetainPacked2752.First64
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

"""
    for h in (False, True):
        key = f"entry{k}{e}{l}{int(h)}"
        args = f"{k} {e} {l} {str(h).lower()}"
        words = []
        for tag, row in enumerate(group(kind(64, 1), k, e, l, 0, int(h))):
            assert max(row) < 2**512
            val = sum(x << (512*i) for i, x in enumerate(row)) if h or tag >= 2 else 0
            words.append(str(val))
            s += f"""private theorem {key}t{tag} :
    directMatrix 64 1 {k} {e} {l} false false {str(h).lower()} {tag} =
      {val} := by decide +kernel

"""
        proofs = " ".join(f"{key}t{t}" for t in range(4))
        s += f"""private def {key} : Line {args} :=
  line {args} {" ".join(words)}
    {proofs}

"""
    return s + f"""def entry{k}{e}{l} : (h : Bool) → Line {k} {e} {l} h
  | false => entry{k}{e}{l}0
  | true => entry{k}{e}{l}1

end RetainPacked2752.First64
"""


def patch(c, k, body):
    n = c-k
    if c < 4 or k > 3 or n > 5:
        return body
    imports = ""
    book = "First64.empty"
    for e in range(n+1):
        l = n-e
        imports += "import " + name(k, e, l) + "\n"
        book = f"(First64.put {book} {k} {e} {l} First64.entry{k}{e}{l})"
    before = f"theorem keep{c}_{k}_eq"
    body = body.replace(before, f"def ranks{c}_{k} := {book}\n\n"+before)
    return imports + body.replace("  decide +kernel", f"  rw [← First64.keep_eq ranks{c}_{k}]\n  decide +kernel")


if __name__ == "__main__":
    print(line(*map(int, sys.argv[1:])), end="")
