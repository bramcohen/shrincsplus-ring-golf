"""Regenerate the SmallV module family from terminal numerals."""
from hashlib import sha256
import re
import subprocess

assert __debug__
widths = [16,32,64]


def render(n,word):
    ns = f"Uniform2754.Small.Packed.Series.Q{n}"
    body = f"""import ShrinkSmallSeries2752
namespace {ns}
set_option maxHeartbeats 120000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 60000
private def t16_11 : Nat := {word}
"""
    keys = {(16,11)}
    for b in reversed(range(11)):
        for u in ([16] if b >= 5 else widths):
            a = 16 if b >= 4 else u
            assert (a,b+1) in keys
            keys.add((u,b))
            body += f"private def t{u}_{b} : Nat := eval% deriveWord {n} {u} {b} t{a}_{b+1}\n"
    assert len(keys) == 22
    body += "def val : ℕ → ℕ → ℕ\n"
    for u,b in sorted(keys):
        body += f" | {u}, {b} => t{u}_{b}\n"
    body += " | _, _ => 0\ndef v := lookup val\n"
    for i,(u,start,length) in enumerate([(16,0,5),(32,0,5),(64,0,5),(16,5,6)]):
        body += f"theorem pass{i} : checks {n} v {u} {start} {length} = true := by decide +kernel\n"
    body += f"""theorem verified (u b : ℕ) (hu : u=16 ∨ u=32 ∨ u=64) (hb : b<11) :
    test low {n} v u b = true := Series.split (z:=val) hu hb pass0 pass1 pass2 pass3
#print axioms pass0
#print axioms pass1
#print axioms pass2
#print axioms pass3
#print axioms verified
end {ns}
"""
    return body


digest = sha256()
old = inputs = bodies = prefixes = suffixes = 0
for n in range(1,29):
    path = f"315d20a4c:src/Uniform2754SmallV{n}.lean"
    src = subprocess.check_output(["git","show",path],text=True)
    word = re.search(r"t16_11 : Nat := (0x[0-9a-f]+)",src)[1]
    radix = 1 << 256
    prefix = int(word,16) % radix**4
    count = max(n-3,0)
    expanded = prefix + (1 << 244)*radix**4*((radix**count-1)//(radix-1))
    assert f"{expanded:#x}" == word
    assert render(n,f"{expanded:#x}") == src
    prefixes += len(f"{prefix:#x}")
    suffixes += count
    digest.update(src.encode())
    old += len(src.encode())
    inputs += len(word)
    bodies += len(src[src.index('private def t16_10'):src.index('#print axioms pass0')].encode())
print(old,inputs,old-inputs,bodies,prefixes,suffixes,digest.hexdigest())
