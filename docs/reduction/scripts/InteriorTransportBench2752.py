"""Emit a standalone Lean kernel timing probe for packed transport lookups."""

from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import InteriorTransportReuse2752 as T


def constants(name, columns, count, stride):
    for i, x in enumerate(columns):
        print(f"def {name}{i} : Nat := {hex(x)}")
    print(f"def reduce{name} (x : Nat) : Nat :=")
    while count > 1:
        count = (count + 1)//2
        g = T.pack([T.B//2]*(stride*count))
        print(f"  let x := half x {T.W*stride*count} {hex(g)}")
    print("  x")


def product(name, k, x):
    return " + ".join(f"{name}{8*k+i} * ({x}).getD {i+2} 0" for i in range(8))


def main():
    rng = Random(2752)
    sel = [tuple(rng.randrange(2**32) for _ in range(10)) for _ in range(36)]
    site = T.compile_band(sel)
    total = sum(site(s, t//4, f, False) for t in range(44) for f in range(8)
                for s in range(t, min(46, t+10)))
    guard = sum(site(44, 11, f, True) for f in (3, 7))
    print("""import Init
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace TransportBench
def pair (a b g : Nat) : Nat :=
  let t := (g + a - b) &&& g
  let m := t - (t >>> 47)
  b ^^^ ((a ^^^ b) &&& m)
def half (x w g : Nat) : Nat := pair (x % (2^w)) (x >>> w) g""")
    constants("N", T.CN, 48, 1)
    constants("G", T.CG, 130, 1)
    constants("L", T.CL, 8, 6)
    print("def sel : List (List Nat) :=", list(map(list, sel)))
    print("def get (s n : Nat) : List Nat := if s < n then [] else sel.getD (s-n) []")
    print("def long (x : List Nat) : Nat := reduceL (" + product("L", 0, "x") + ")")
    print("def longs := sel.map long")
    for j in range(4):
        bits = T.pack((i >> j) & 1 for i in range(16))
        print(f"def bit{j} : Nat := {hex(bits)}")
    for j in range(1, 4):
        bits = T.pack(int(i % 4 == j) for i in range(16))
        print(f"def sel{j} : Nat := {hex(bits)}")
    print("""def tag (d : Nat) := if d == 0 then bit0 else if d == 1 then bit1 else
  if d == 2 then bit2 else bit3
def make (s : Nat) : Nat :=
  if s < 10 then 0 else
  let a := (s-10)/4""")
    for k in range(4):
        print(f"  let p{k} := " + product("N", k, f"get s {10+k}"))
    print("""  let x := p0 + (if (s-11)/4 == a then p1 else 0) +
    (if (s-12)/4 == a then p2 else 0) + (if (s-13)/4 == a then p3 else 0)
  let z := p0+p1+p2+p3
  let early := ((get s 10).getD 0 0 + 3*(get s 10).getD 1 0)*bit0 +
    (get s 11).getD 1 0*tag (a-(s-11)/4)
  let late := fun k => if s < k+14 then 0 else
    (((longs.getD (s-(k+14)) 0) >>> (48*k)) % 281474976710656) * tag (a-(s-(k+14))/4)
  early + sel1*reduceN x + sel2*reduceN (z-x) + sel3*reduceN z +
    late 0 + late 1 + late 2 + late 3 + late 4 + late 5
def words := (List.range 46).map make
def read (s b f : Nat) : Nat :=
  let m := 15 - ((2*(7-f)) >>> (b - (s-10)/4))
  ((words.getD s 0) >>> (48*m)) % 281474976710656
def slots (t : Nat) := (List.range 8).foldl (fun v f =>
  (List.range (min 46 (t+10)-t)).foldl (fun r i => r + read (t+i) (t/4) f) v) 0
def terminal (f : Nat) : Nat :=
  let onDate := fun n =>
    let d := 11 - (44-n)/4
    if d > 3 || (f >>> (d-1)) % 2 == 1 then true else false
  let take := fun n => if onDate n then get 44 n else []
  let early := 3*(take 9).getD 0 0 + 7*(take 9).getD 1 0 +
    (take 10).getD 0 0 + 3*(take 10).getD 1 0 + (take 11).getD 1 0""")
    print("  let joint := reduceG (" + " + ".join(
        product("G", k, f"take {k+9}") for k in range(5)) + ")")
    print("""  let late := fun k => if onDate (k+14) then
    ((longs.getD (44-(k+14)) 0) >>> (48*k)) % 281474976710656 else 0
  early + joint + late 0 + late 1 + late 2 + late 3 + late 4 + late 5
set_option Elab.async false
set_option profiler true""")
    print(f"theorem ordinary : (List.range 44).foldl (fun x t => x + slots t) 0 = {total} := by decide +kernel")
    print(f"theorem guards : terminal 3 + terminal 7 = {guard} := by decide +kernel")
    print("#print axioms ordinary\n#print axioms guards\nend TransportBench")


if __name__ == "__main__":
    main()
