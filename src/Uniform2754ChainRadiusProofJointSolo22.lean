import Uniform2754ChainRadiusProofJointExpanded22
namespace RadiusMini.Extended
open WarmMini WarmMini.Tail
set_option maxHeartbeats 250000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000

def order (slot t : Nat) : Nat :=
  if slot=2 then
    if t ≤ 5 then 402-4*t else if t ≤ 10 then 362 else 314
  else
    if t ≤ 5 then 424-12*t else if t ≤ 10 then 256 else 160

def single (slot t B n : Nat) :=
  if slot=2 then Card22x2.dx508 22 B (decide (12<n)) false n (order slot t)
  else Card22x3.dx508 22 B (decide (12<n)) false n (order slot t)

def isolated (slot t : Nat) (big : Bool) : Array Nat :=
  let (ops,_) := expanded slot big false
  ((Array.range 23).mapM (fun n => largeCompute ops ops.size n (order slot t))).run' {}

elab "isolatedLong " s:num t:num : term => do
  let lo := isolated s.getNat t.getNat false
  let hi := isolated s.getNat t.getNat true
  let vals := (List.range 23).map fun i => Lean.mkNatLit (if i≤12 then lo[i]! else hi[i]!)
  return ← Lean.Meta.mkListLit (Lean.mkConst `Nat) vals

def exactSingle (slot t : Nat) (xs : List Nat) :=
  ∀ n : Fin 23, single slot t 1 n.val < 2^1440 ∧
    single slot t (2^1440) n.val = xs[n.val]?.getD 0
end RadiusMini.Extended
