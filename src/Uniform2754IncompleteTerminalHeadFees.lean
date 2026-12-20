import Uniform2754IncompleteTerminalBothTails
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
variable (p : ℕ → ℚ≥0 × ℚ≥0) (U : Finset (Fin n))

def bitCost (v : Run) : ℚ := (2:ℚ)⁻¹ ^ spent v

def arrivalPrice (b : ℕ) (x : Fin n → Choice) (i : Fin n) : ℚ :=
  if i ∈ U then ((p (lagAt b (x i).1)).2 : ℚ) else ((p (lagAt b (x i).1)).1 : ℚ)

def entryCost (b : ℕ) (x : Fin n → Choice) (i : Fin n) :=
  arrivalPrice p U b x i * bitCost (x i).1

theorem runFee {B w : ℕ} (lo : B ≤ w) (bs : List Bool) (x : Fin n → Choice) (i : Fin n) :
    unitFee p (decide (i ∈ U)) (runHead B bs w (x i).1) = entryCost p U (w-B) x i := by
  rw [unitFee,headLag bs lo,headSize,entryCost,bitCost,inv_pow,div_eq_mul_inv]
  simp [arrivalPrice]

theorem combinedFee (bs : List Bool) (x y : Fin n → Choice) (i : Fin n) :
    unitFee p (decide (i ∈ U)) (combined bs (x i).1 (y i).1) =
      entryCost p U 0 x i * bitCost (y i).1 := by
  rw [combined,exFee,runFee p U le_rfl,headSize,bitCost,inv_pow,one_div]
theorem lastFee (bs : List Bool) (y : Fin n → Choice) (i : Fin n)
    (h : starts (y i).1 = true) :
    unitFee p (decide (i ∈ U)) (lastHeads 40 bs y i) =
      (if i ∈ U then ((p 0).2 : ℚ) else ((p 0).1 : ℚ)) * bitCost (y i).1 := by
  have z : lagAt 0 (y i).1 = 0 := by
    cases a : (y i).1 <;> rw [a] at h <;> first | rfl | contradiction
  rw [lastHeads,runFee p U le_rfl,entryCost,arrivalPrice,show 40-40=0 by decide,z]

#print axioms runFee
#print axioms combinedFee
#print axioms lastFee
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
