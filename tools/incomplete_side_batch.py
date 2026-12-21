"""Generate one checked batch of packed side computations.

Input lanes share L and p. Each lane is a pair of minimum age and count cap.
Use age 1 to get both the age 0 and age 1 outputs. The optional stop limit
restricts both sides to a smaller test problem.
"""
import argparse
import re


def boundaries(stop, width, lanes, gap, budget):
    """Limit the estimated packed digit work in each segment."""
    used = 0
    for r in reversed(range(stop)):
        cost = (stop - r + 100) * width * lanes * (gap + 4)
        if used and used + cost > budget:
            yield r + 1
            used = 0
        used += cost
    yield 0


def generate(name, length, price, keys, bits, work, shift, stop, budget):
    if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", name):
        raise ValueError("expected a Lean namespace starting with a capital letter")
    if not (1 <= length <= 8 and 1 <= price <= 12 and 0 < stop <= 2048-length):
        raise ValueError("outside the side grid")
    if not keys or any(m not in (1, 2, 3) or not 2 <= c <= 28 for m, c in keys):
        raise ValueError("expected age 1 to 3 and cap 2 to 28")
    if not (0 < bits < work and shift >= 24 and budget > 0):
        raise ValueError("invalid scale, work width, shift or chunk budget")
    n = stop + 1
    height = 10 - (length-1).bit_length()
    t = max(2, len(keys))
    w = ((work + shift + 10 + 7)//8)*8
    stride = t*w
    top = max(c for _, c in keys).bit_length()
    lines = []
    emit = lines.append
    emit(f"""import Lean.Elab.Term
import Uniform2754IncompleteSideSweep

namespace Uniform2754.SideEval.Wide.{name}
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

def unit := 2^{bits} * ones {w} {t}
def full := ones {w} {n*t}
def prefixOnes (count : Nat) := Nat.shiftRight full (({n*t}-count)*{w})
def fits (r z : Nat) := Nat.beq (Nat.land z (prefixOnes (({n}-r)*{t}) * (2^{work}-1))) z
""")
    for j in range(11):
        terms = [f"(rates {stride} {n} {length} {height} {cap} {j} <<< {k*w})"
                 for k, (_, cap) in enumerate(keys)]
        emit(f"def bank{j} := " + " +\n    ".join(terms))
        lo = max(0, j+1-height)
        expr = "0"
        for bit in range(lo, j+top):
            mask = f"mask{j}_{bit}"
            emit(f"def {mask} := plane {w} {n*t} {work} bank{j} {bit}")
            expr = f"Nat.add ({expr}) (Nat.shiftLeft (Nat.land v {mask}) {bit})"
        emit(f"def multiply{j} (v : Nat) :=\n  {expr}")
        emit(f"theorem multiply{j}Eq (v : Nat) : multiply{j} v =\n"
             f"    product {w} {n*t} {work} bank{j} v {lo} {j+top-lo} := rfl\n")
    emit("def weighted (v : Nat) : Nat → Nat")
    for j in range(11):
        emit(f"  | {j} => multiply{j} v")
    emit("  | _ => 0\n")
    emit("def allow (v : Nat) : Nat → Nat")
    for j in range(3):
        block = sum(((1 << w)-1) << (k*w) for k, (m, _) in enumerate(keys)
                    if m <= max(1, j))
        emit(f"  | {j} => Nat.land v (ones {stride} {n} * {block})")
    emit(f"""  | _ => v

def cost (b v : Nat) :=
  let j := 10-(radius b).log2
  let a := base j (b / radius b / 2) {price}
  let den := a.2 * 2048 * {price}
  let f := ((a.1 <<< {shift})+a.2-1)/a.2
  let g := ((1000*a.1 <<< {shift})+den-1)/den
  let z := Nat.add (Nat.mul f v) (Nat.mul g (weighted v j))
  let o := prefixOnes (({n}-b)*{t})
  allow (Nat.land (Nat.shiftRight (Nat.add z (o * (2^{shift}-1))) {shift})
    (o * (2^{work+10}-1))) j

open Lean""")
    for side, gap in (("Left", length-1), ("Right", length)):
        cuts = list(boundaries(stop, w, t, gap, budget))
        emit(f"""
namespace {side}
def runSide := segment cost fits unit {stride} {gap}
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
def values := roots unit {stride} {gap} result
#print axioms chain
#print axioms ok
end {side}
""")
    emit("def totals : List Nat := [")
    terms = []
    for k, (m, _) in enumerate(keys):
        for out in ([1, 2] if m == 1 else [2]):
            terms.append(f"  pairedTotal {w} {t} {n} {k} Left.values.{out} Right.values.{out}")
    emit(",\n".join(terms) + "]")
    emit(f"""elab "numbers{name}" : term => do
  return toExpr totals
def output : List Nat := numbers{name}
theorem calculated : totals = output := by decide +kernel
#print axioms calculated
end Uniform2754.SideEval.Wide.{name}""")
    return "\n".join(lines)


def bridge(name, length, price, keys, bits, work, shift, stop, budget):
    """Write the comparison theorems after the computational declarations."""
    t = max(2, len(keys))
    w = ((work + shift + 10 + 7)//8)*8
    n = stop+1
    height = 10-(length-1).bit_length()
    top = max(c for _, c in keys).bit_length()
    caps = [c for _, c in keys]
    ages = [m for m, _ in keys]
    lines = []
    emit = lines.append
    emit(f"""
namespace Uniform2754.SideEval.Wide.{name}
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option Elab.async false

def spec : Batch :=
  ⟨{stop}, {length}, {height}, {price}, {w}, {work}, {shift}, {bits}, {t}, {top},
    fun i => ({caps} : List ℕ).getD i 0,
    fun i => ({ages} : List ℕ).getD i 3⟩

theorem grid : spec.Grid := by
  constructor <;> simp only [spec] <;> decide

theorem prefixEq (r : ℕ) :
    prefixOnes (({n}-r)*{t}) = ones {w} (({n}-r)*{t}) :=
  onesDrop (by decide) (Nat.mul_le_mul_right {t} (Nat.sub_le {n} r))

theorem fitsEq : fits = spec.fits := by
  funext r z
  rw [fits,prefixEq]
  rfl

""")
    for j in range(11):
        emit(f"theorem bankEq{j} : bank{j} = spec.stack {j} {t} := by decide +kernel")
    emit("""theorem weightedEq (v j : ℕ) (hj : j ≤ 10) :
    weighted v j = spec.weighted v j := by
  interval_cases j""")
    for j in range(11):
        emit(f"  · rw [weighted,multiply{j}Eq,bankEq{j}]; rfl")
    for j in range(3):
        block = sum(((1 << w)-1) << (k*w) for k, (m, _) in enumerate(keys)
                    if m <= max(1, j))
        emit(f"theorem maskEq{j} : {block} = vec {w} {t} (fun k =>\n"
             f"    if spec.keep k {j} then 2^{w}-1 else 0) := by decide +kernel")
    emit(f"""
theorem allowEq (v j : ℕ) : allow v j = spec.allow v j := by
  match j with
  | 0 => rw [allow,maskEq0]; rfl
  | 1 => rw [allow,maskEq1]; rfl
  | 2 => rw [allow,maskEq2]; rfl
  | i+3 => rw [allow,Batch.allow,if_neg (by omega)] <;> omega

theorem costEq : cost = spec.cost := by
  funext e v
  simp only [cost,prefixEq,allowEq,weightedEq v _ (Nat.sub_le 10 _),
    Batch.cost,decode,combine,upward,roundUp,Nat.shiftLeft_eq,one_mul,Nat.mul_assoc]
  rfl
""")
    for side, gap in (("Left", length-1), ("Right", length)):
        emit(f"""theorem verified{side} : spec.checked {gap} {side}.result := by
  refine ⟨?_,{side}.ok⟩
  have h := {side}.chain
  rw [{side}.runSide,costEq,fitsEq] at h
  exact h
""")
    idx = 0
    for k, (m, cap) in enumerate(keys):
        for age in ([0,1] if m == 1 else [m]):
            out = 1 if age == 0 else 2
            emit(f"""theorem amount{idx} :
    spec.amount {k} {age} Left.result Right.result = output.getD {idx} 0 :=
  congrArg (fun xs => xs.getD {idx} 0) calculated
theorem fitsL{idx} : fits 0 Left.values.{out} = true := by decide +kernel
theorem fitsR{idx} : fits 0 Right.values.{out} = true := by decide +kernel""")
            if stop == 2048-length:
                emit(f"""theorem bound{idx} :
    block {age} {length} {height} {cap} {price} (2^{bits}) 0 {n} ≤ output.getD {idx} 0 := by
  have h := Batch.blockLe (k := {k}) (m := {age}) grid (by decide) (by decide)
    (by decide) (by decide) verifiedLeft verifiedRight
    (by rw [←fitsEq]; exact fitsL{idx}) (by rw [←fitsEq]; exact fitsR{idx})
  have e := h.trans_eq amount{idx}
  change block {age} spec.L spec.h (spec.cap {k}) spec.p spec.scale 0 (2049-spec.L) ≤ _ at e
  simp only [Batch.scale, spec, List.getD, List.getElem?_cons_zero,
    {"List.getElem?_cons_succ, " if k else ""}Option.getD] at e
  exact e
def key{idx} : Key {age} {length} {height} {cap} :=
  ⟨{price}, {bits}, output.getD {idx} 0, by decide, by decide, by decide, bound{idx}⟩
#print axioms key{idx}""")
            idx += 1
    emit(f"""#print axioms verifiedLeft
#print axioms verifiedRight
end Uniform2754.SideEval.Wide.{name}""")
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name")
    parser.add_argument("length", type=int)
    parser.add_argument("price", type=int)
    parser.add_argument("keys", nargs="+", help="m,cap pairs")
    parser.add_argument("--bits", type=int, required=True)
    parser.add_argument("--work", type=int, required=True)
    parser.add_argument("--shift", type=int, default=29)
    parser.add_argument("--stop", type=int)
    parser.add_argument("--budget", type=int, default=320_000_000)
    parser.add_argument("--link", metavar="MODULE",
                        help="emit comparison proofs importing the replay module")
    args = parser.parse_args()
    keys = [tuple(map(int, key.split(","))) for key in args.keys]
    stop = 2048-args.length if args.stop is None else args.stop
    params = (args.name, args.length, args.price, keys, args.bits, args.work,
              args.shift, stop, args.budget)
    text = generate(*params)
    if args.link:
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_.]*", args.link):
            parser.error("expected the imported module name")
        print("import Uniform2754IncompleteSideBatchTotal")
        print("import Uniform2754IncompleteSideCertificate")
        print("import", args.link)
        print(bridge(*params))
    else:
        print(text)
