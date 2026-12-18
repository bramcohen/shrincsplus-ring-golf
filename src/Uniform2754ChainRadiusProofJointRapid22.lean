import Uniform2754ChainRadiusProofJointMixedBatch22
namespace RadiusMini.Mixed
open RadiusMini.Trial RadiusMini.Extended
set_option maxRecDepth 44000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 1500000

-- Only for proposing prices. The independent checker uses the original recurrence.
def suggest (B live u : Nat) :=
  let n := live-u
  if u≥6 then den * 2048^live
  else 2048^u * add (22-live) fun j =>
    (add n fun k => (mulDown n k / mulDown k k)*2048^(n-k)*8^k*fee u (j+k)) * B^j

def fastStrip (C : Array Nat) (live p y : Nat) (m : Fin 16) :=
  let v := WarmCore.Cube16B8.data live p y
  add live fun u => WarmCore.amount v (m.val*(live+1)+u) * C[u]!

def rapidQuotes (s p D : Nat) :=
  let unit := 2^500*(2^42)^44*den*2048^88
  let b := base
  let C := (List.finRange 16).map (nucleus b s p D)
  let coeffs := ((List.range (s+p+1)).map (suggest b (s+p))).toArray
  ((List.range (p+1)).flatMap fun y =>
    let w := (C.zipWith (· * ·) ((List.finRange 16).map (fastStrip coeffs (s+p) p y))).sum
    (List.range (8-p-D+1)).map fun γ =>
      let z := w * (2048*b+8)^γ * (2048*b+1)^(8-p-D-γ)
      let t := (z/b^(22-(s+p))%b) * (2048^(3*22)*mulDown D D)
      (t*2^320+unit-1)/unit)

elab "rapidBatch22 " s:num p:num D:num : term => do
  let xs := rapidQuotes s.getNat p.getNat D.getNat
  return ← Lean.Meta.mkListLit (Lean.mkConst `Nat) (xs.map Lean.mkNatLit)


def speedSample := rapidBatch22 14 6 2
theorem speedCheck : ∀ y : Fin 7, fusedValid 14 6 2 y.val 0 speedSample[y.val]! := by
  unfold fusedValid
  decide +kernel
#print axioms speedCheck
end RadiusMini.Mixed
