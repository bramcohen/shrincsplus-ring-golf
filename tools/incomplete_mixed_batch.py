"""Generate kernel checks for one four-lane mixed price.

Only the two alias marks are needed inside the sweep. The source mark is
possible only at the boundary. Evaluate it from checked intermediate frames.
"""
import argparse
import re

from incomplete_side_batch import boundaries


def balanced(left, right):
    # Bits 0 and 1 represent the two alias directions, bit 2 the source.
    # Reflection exchanges the two directions on the right side.
    a = 4 * (left & 3) + (left >> 2)
    b = 8 * (right & 1) + 2 * (right & 2) + 2 * (right >> 2)
    return not (a & b) and (a | b) in (0, 6, 9, 15)


def generate(name, length, age, cap, price, expected=None):
    if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", name):
        raise ValueError("invalid Lean namespace")
    if not (1 <= length <= 4 and age in (0, 1, 2) and 2 <= cap <= 28 and price in (7, 9)):
        raise ValueError("outside mixed grid")
    stop = 2048 - length
    n = stop + 1
    height = 10 - (length-1).bit_length()
    top = cap.bit_length()
    lines = []
    emit = lines.append
    emit(f"""import Lean.Elab.Term
import Uniform2754IncompleteSideSamples

namespace Uniform2754.SideEval.Wide.{name}
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option Elab.async false

def unit := 2^76
def full := ones 128 {n*4}
def prefixOnes (count : Nat) := Nat.shiftRight full (({n*4}-count)*128)
def fits (r z : Nat) := Nat.beq (Nat.land z (prefixOnes (({n}-r)*4) * (2^78-1))) z
""")
    for j in range(11):
        emit(f"def bank{j} := rates 512 {n} {length} {height} {cap} {j} * ones 128 4")
        lo = max(0, j+1-height)
        expr = "0"
        for bit in range(lo, j+top):
            mask = f"mask{j}_{bit}"
            emit(f"def {mask} := plane 128 {n*4} 78 bank{j} {bit}")
            expr = f"Nat.add ({expr}) (Nat.shiftLeft (Nat.land v {mask}) {bit})"
        emit(f"def multiply{j} (v : Nat) :=\n  {expr}")
        emit(f"theorem multiply{j}Eq (v : Nat) : multiply{j} v =\n"
             f"    product 128 {n*4} 78 bank{j} v {lo} {j+top-lo} := rfl\n")
    emit("def weighted (v : Nat) : Nat → Nat")
    for j in range(11):
        emit(f"  | {j} => multiply{j} v")
    emit(f"""  | _ => 0

def move1 := ones 512 {n} * ((2^128-1)*(1+2^256))
def move2 := ones 512 {n} * (2^256-1)
def marked (b z : Nat) :=
  let x := b / 2
  let d := min x (1024-x)
  let den := {price} * max 24 (2^(1+Nat.log2 (2*d+1)))
  let a := ((1000 <<< 17)+den-1)/den
  if d < 512 then
    if x < 512 then Nat.mul a (Nat.shiftLeft (Nat.land z move1) 128)
    else Nat.mul a (Nat.shiftLeft (Nat.land z move2) 256)
  else 0

def cost (b v : Nat) :=
  let j := 10-(radius b).log2
  if j < {age} then 0 else
    let z := Nat.add (Nat.mul {((price << 23)+999)//1000} v) (Nat.shiftLeft (weighted v j) 12)
    let o := prefixOnes (({n}-b)*4)
    let u := if j = 10 then Nat.add (Nat.shiftLeft z 17) (marked b z) else Nat.shiftLeft z 17
    Nat.land (Nat.shiftRight (Nat.add u (o * (2^40-1))) 40) (o * (2^88-1))

def source (b v : Nat) :=
  let den := 1000*b
  let f := (({price} * max b 24 <<< 23)+den-1)/den
  Nat.shiftLeft (roundUp 128 (({n}-b)*4) 88 23 (Nat.mul f v)) (512*b)

open Lean""")
    edges = [1 << i for i in range(1, 11-age)]
    for side, gap in (("Left", length-1), ("Right", length)):
        cuts = sorted(set(boundaries(stop,128,4,gap,260000000)) | set(edges), reverse=True)
        emit(f"""
namespace {side}
def runSide := segment cost fits unit 512 {gap}
def z0 := emptyFrame
elab "frames{name}{side}" : term => do
  return toExpr (proposals runSide {cuts} {stop} emptyFrame)
def samples : List Frame := frames{name}{side}
""")
        hi = stop
        for i, lo in enumerate(cuts):
            emit(f"def z{i+1} := samples.getD {i} emptyFrame")
            emit(f"theorem check{i} : runSide {lo} {hi} z{i} = z{i+1} := by decide +kernel")
            hi = lo
        emit(f"def result := z{len(cuts)}")
        emit(f"theorem chain : Chain runSide {stop} emptyFrame result := by")
        for i in range(len(cuts)):
            emit(f"  refine .step (by decide) check{i} ?_")
        emit(f"""  exact .done _
theorem ok : result.2.2 = true := by decide +kernel
def plain := unit + tally 0 result.1""")
        terms = [f"source {b} (unit + tally {gap+1} z{cuts.index(b)+1}.1)" for b in edges]
        emit("def boundary := " + " +\n    ".join(terms))
        emit(f"""theorem plainFits : plain < 2^{n*512} := by decide +kernel
theorem boundaryFits : boundary < 2^{n*512} := by decide +kernel
#print axioms plainFits
#print axioms boundaryFits
#print axioms chain
#print axioms ok
end {side}
""")
    for side in ("Left", "Right"):
        for i in range(8):
            root = "plain" if i < 4 else "boundary"
            emit(f"def {side}{i} := isolate 128 4 {n} {i%4} {side}.{root}")
    pairs = [f"(((Left{i} * Right{j}) >>> {stop*512}) &&& (2^512-1))" for i in range(8) for j in range(8) if balanced(i,j)]
    emit("def total := " + " +\n    ".join(pairs))
    if expected is None:
        emit(f"""elab "number{name}" : term => do
  return toExpr total
def output : Nat := number{name}
#eval output""")
    else:
        emit(f"def output : Nat := {int(expected)}")
    emit(f"""theorem calculated : total = output := by decide +kernel
#print axioms calculated
end Uniform2754.SideEval.Wide.{name}""")
    return "\n".join(lines)


def link(name, length, age, cap, price):
    stop = 2048-length
    n = stop+1
    lines = []
    emit = lines.append
    emit(f"""import Uniform2754IncompleteSideFlagEvidence
import Uniform2754IncompleteSideFlagFast
import Uniform2754IncompleteSideFlagDot
import {name}

namespace Uniform2754.SideEval.Wide.{name}
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1100000
set_option Elab.async false

def spec : Four.Spec :=
  ⟨{stop},{length},{10-(length-1).bit_length()},{price},{cap},{age},{cap.bit_length()}⟩

theorem valid : spec.Valid := by
  refine ⟨?_,by decide⟩
  constructor <;> simp only [spec,Four.Spec.batch] <;> decide

theorem prefixEq (r : ℕ) :
    prefixOnes (({n}-r)*4) = ones 128 (({n}-r)*4) :=
  onesDrop (by decide) (Nat.mul_le_mul_right 4 (Nat.sub_le {n} r))

theorem fitsEq : fits = spec.batch.fits := by
  funext r z
  rw [fits,prefixEq]
  rfl
""")
    for j in range(11):
        emit(f"theorem bankEq{j} : bank{j} = spec.batch.stack {j} 4 := by decide +kernel")
    emit("""theorem weightedEq (v j : ℕ) (hj : j ≤ 10) :
    weighted v j = spec.batch.weighted v j := by
  interval_cases j""")
    for j in range(11):
        emit(f"  · rw [weighted,multiply{j}Eq,bankEq{j}]; rfl")
    emit("""
theorem costEq : cost = spec.cost := by
  rw [← Four.Spec.fastEq]
  funext b v
  simp only [cost,prefixEq,weightedEq v _ (Nat.sub_le 10 _)]
  rfl
""")
    edges = [1 << i for i in range(1, 11-age)]
    for side, gap in (("Left", length-1), ("Right", length)):
        cuts = sorted(set(boundaries(stop,128,4,gap,260000000)) | set(edges), reverse=True)
        emit(f"""namespace {side}
theorem verified : Chain (segment spec.cost spec.batch.fits unit 512 {gap})
    spec.last emptyFrame result ∧ result.2.2 = true := by
  have h := chain
  rw [runSide,costEq,fitsEq] at h
  exact ⟨h,ok⟩

theorem cut0 : Snapshot cost fits unit 512 {gap} {stop} {stop} z0 :=
  Snapshot.initial""")
        for i, lo in enumerate(cuts):
            emit(f"theorem cut{i+1} : Snapshot cost fits unit 512 {gap} {stop} {lo} z{i+1} :=\n"
                 f"  cut{i}.advance (by decide) check{i}")
        emit("def sample : Nat → Frame")
        for j, b in enumerate(edges, 1):
            emit(f"  | {j} => z{cuts.index(b)+1}")
        emit("  | _ => emptyFrame")
        emit(f"""theorem snapshots (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ {len(edges)}) :
    Snapshot spec.cost spec.batch.fits unit 512 {gap} spec.last (2^j) (sample j) := by
  rw [←costEq,←fitsEq]
  interval_cases j""")
        for b in edges:
            emit(f"  · exact cut{cuts.index(b)+1}")
        emit(f"""
theorem sources :
    boundary = ∑ j ∈ Finset.range {len(edges)}, spec.sourceAt {gap} j := by
  rw [← Four.Spec.sourceSumEq spec {gap} {len(edges)} sample snapshots]
  simp only [Four.Spec.sourceSum,Nat.zero_add]
  rfl

def data : Four.Spec.Run spec {gap} :=
  Four.Spec.Run.ofResult result boundary verified sources plainFits boundaryFits

#print axioms data
#print axioms sources
#print axioms snapshots
#print axioms verified
end {side}
""")
    pairs = []
    for i in range(8):
        for j in range(8):
            if balanced(i, j):
                a = "plain" if i < 4 else "boundary"
                b = "plain" if j < 4 else "boundary"
                pairs.append(f"flagDot {n} {i%4} {j%4} Left.{a} Right.{b}")
    emit("theorem amount :\n    " + " +\n    ".join(pairs) + " = output := calculated")
    emit(f"""theorem totalEq : Left.data.total Right.data = output := amount
theorem evidence : Four.Spec.Evidence spec output :=
  ⟨valid,by decide,by decide,rfl,Left.data,Right.data,totalEq⟩
#print axioms evidence
#print axioms totalEq
#print axioms amount
end Uniform2754.SideEval.Wide.{name}""")
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name")
    for key in ("length", "age", "cap", "price"):
        parser.add_argument(key, type=int)
    parser.add_argument("--expected", type=int)
    parser.add_argument("--link", action="store_true")
    args = vars(parser.parse_args())
    if args.pop("link"):
        if args.pop("expected") is not None:
            parser.error("--expected only applies to numerical replay")
        print(link(**args))
    else:
        print(generate(**args))
