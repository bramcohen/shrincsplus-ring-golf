import Uniform2754ChainRadiusProofJointMixedMini22
import Lean.Meta.AppBuilder

namespace RadiusMini.Mixed
open WarmMini RadiusMini.Trial RadiusMini.Card RadiusMini.Extended
set_option maxRecDepth 44000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 1500000

def nucleus (B s p D : Nat) (m : Fin 16) :=
  add (14-s) fun a => mulDown (14-s) a * jet B (s+p) D a m * (2048*B+8)^(14-s-a)

def jointNucleus (B s p D y : Nat) :=
  ((List.finRange 16).map fun m => nucleus B s p D m * strip s p y B m).sum

def combine (B s p D y γ : Nat) :=
  jointNucleus B s p D y * (2048*B+8)^γ * (2048*B+1)^(8-p-D-γ)

def fusedAt (s p D y γ : Nat) :=
  (combine base s p D y γ / base^(22-(s+p)) % base) * (2048^(3*22) * mulDown D D)

def fusedValid (s p D y γ w : Nat) :=
  combine 1 s p D y γ < base ∧
    fusedAt s p D y γ * 2^320 ≤ w * (2^500*(2^42)^44*den*2048^88)

def quoteList (s p D : Nat) :=
  let unit := 2^500*(2^42)^44*den*2048^88
  let b := base
  let C := (List.finRange 16).map (nucleus b s p D)
  ((List.range (p+1)).flatMap fun y =>
    let w := (C.zipWith (· * ·) ((List.finRange 16).map (strip s p y b))).sum
    (List.range (8-p-D+1)).map fun γ =>
      let z := w * (2048*b+8)^γ * (2048*b+1)^(8-p-D-γ)
      let t := (z/b^(22-(s+p))%b) * (2048^(3*22)*mulDown D D)
      (t*2^320+unit-1)/unit)

elab "mixedBatch22 " s:num p:num D:num : term => do
  let xs := quoteList s.getNat p.getNat D.getNat
  return ← Lean.Meta.mkListLit (Lean.mkConst `Nat) (xs.map Lean.mkNatLit)

def batch := mixedBatch22 3 3 2
theorem batch_ok : ∀ y γ : Fin 4, fusedValid 3 3 2 y.val γ.val batch[y.val*4+γ.val]! := by
  unfold fusedValid
  decide +kernel
#print axioms batch_ok
end RadiusMini.Mixed
