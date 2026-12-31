import RootFitsAlias
namespace Short2755.Primary.RootGame.FitsCert
open Windows RateAudit Finset Grid.Join.CoverageSplit.RootInput Placement.Decode
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 5000
def locate (l : Location) : P := (aliasEquiv.symm l).1
theorem sumBy (f : P → ℚ) : (∑ l, f (locate l)) = ∑ p, copies (cls p)*f p := by
 rw [←aliasEquiv.sum_comp (fun l => f (locate l)),Fintype.sum_sigma]
 simp only [locate,Equiv.symm_apply_apply,sum_const,card_univ,multiplicity,nsmul_eq_mul]
attribute [local irreducible] live weight cls
theorem drawEq (a : Bad) (p : P) : (draw a).wt p =
  if p ∈ live a then (copies (cls p) : ℚ) / weight a else 0 := by
 unfold draw
 change (if p ∈ live a then Distinct.rate (weight a) (cls p) else 0) = _
 split
 · rfl
 · rfl
attribute [local irreducible] draw copies
theorem liveMean (a : Bad) (f : P → ℚ) :
  umean Location (fun l => if locate l ∈ live a then f (locate l) else 0) =
  (weight a : ℚ)/Z * (draw a).ev f := by
 have h : (weight a:ℚ) ≠ 0 := by
  have e := (show 0 < Zm by decide +kernel).trans_le (liveMass a).1
  positivity
 unfold umean
 rw [sumBy (fun p => if p ∈ live a then f p else 0),Fintype.card_fin,show Alt131.Z = Z by decide +kernel]
 rw [Law.ev,mul_sum,sum_div]
 refine sum_congr rfl fun p _ => ?_
 have scalar (u x b z : ℚ) (ub : b ≠ 0) (Q : Prop) [Decidable Q] :
   u*(if Q then x else 0)/z = b/z*((if Q then u/b else 0)*x) := by
  split
  · simp only [div_eq_mul_inv]
    calc
     _ = b*b⁻¹*(u*x*z⁻¹) := by rw [mul_inv_cancel₀ ub,one_mul]
     _ = _ := by ring
  · ring
 rw [drawEq]
 exact scalar (copies (cls p)) (f p) (weight a) Z h (p ∈ live a)
end
end Short2755.Primary.RootGame.FitsCert
