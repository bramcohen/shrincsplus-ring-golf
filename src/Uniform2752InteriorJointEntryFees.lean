import Uniform2752InteriorJointCrossSum

/-! JointEntryFees2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Uniform2752InteriorBandMatrix Uniform2752InteriorBandValue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
def gate (n h : ℕ) (m : Bool) (c j t : ℕ) (a : Allowance) :=
  if c = n ∧ h = j ∧ t = m.toNat then a else ⟨0,0,0⟩

def scaled (den x : ℕ) : ℚ := (x : ℚ)/den

private theorem singletonFee (den n h : ℕ) (m : Bool) (c : ℕ) (e : Entry) :
    localFee den n h m [(c,e)] =
      if c = n ∧ h = e.h then rates den m e else ⟨0,0,0⟩ := by
  by_cases a : c = n <;> by_cases b : h = e.h <;>
    simp [localFee,fees,a,b,Gather.plusZero]

private theorem coreUnits (den n h : ℕ) (m : Bool) (c j t x y : ℕ) (ht : t ≤ 1) :
    localFee den n h m [(c,add6 (unit6 j (t*3) x) (unit6 j (t*3+1) y))] =
      gate n h m c j t ⟨scaled den x,scaled den y,0⟩ := by
  rw [singletonFee]
  have e : t = 0 ∨ t = 1 := by omega
  rcases e with rfl | rfl <;> cases m <;>
    simp [add6,unit6,rates,gate,scaled]

private theorem tailUnit (den n h : ℕ) (m : Bool) (c j t z : ℕ) (ht : t ≤ 1) :
    localFee den n h m [(c,unit6 j (t*3+2) z)] =
      gate n h m c j t ⟨0,0,scaled den z⟩ := by
  rw [singletonFee]
  have e : t = 0 ∨ t = 1 := by omega
  rcases e with rfl | rfl <;> cases m <;>
    simp [unit6,rates,gate,scaled]

def coreScale (M : MatIn) (j : ℕ) := mk.ratio ^ (j-M.l) * mk.scale

theorem coreFee (den n h : ℕ) (m : Bool) (M : MatIn) (c j t : ℕ)
    (row : List ℕ) (ht : t ≤ 1) :
    localFee den n h m (coreParts mk M (c,j,t,row)) =
      gate n h m c (min j M.l) t
        ⟨scaled den ((Uniform2752InteriorBandMatrix.split mk M c j row).1 * coreScale M j),
          scaled den ((Uniform2752InteriorBandMatrix.split mk M c j row).2 * coreScale M j),0⟩ := by
  simp only [coreParts]
  split
  · rename_i z
    simp [z.1,z.2,scaled,gate,localFee,fees]
  · exact coreUnits den n h m c (min j M.l) t _ _ ht

def tailEval (M : MatIn) (c : ℕ) (terms : List (ℕ × ℕ)) :=
  let p := M.sites.foldl max 0 - mk.u*c
  terms.foldl (fun s t => s + t.2*p^t.1) 0

theorem tailFee (den n h : ℕ) (m : Bool) (M : MatIn) (c j t : ℕ)
    (terms : List (ℕ × ℕ)) (ht : t ≤ 1) :
    localFee den n h m (tailParts mk M (matrixCap M) (c,j,t,terms)) =
      gate n h m c j t ⟨0,0,scaled den (matrixCap M * tailEval M c terms)⟩ := by
  by_cases z : tailEval M c terms = 0
  · unfold tailEval at z ⊢
    simp [tailParts,z,scaled,gate,localFee,fees]
  · unfold tailEval at z ⊢
    simp only [tailParts,if_neg z]
    exact tailUnit den n h m c j t _ ht

#print axioms coreFee
#print axioms tailFee
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
