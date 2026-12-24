import Uniform2754LightMarkedRoot

/-! UNTESTED. The root numerator split by the count `l` of occupied lanes: `rootTerm u q p l` is one summand of
`rootSparseQ`, `rootTermsOk` checks supplied bounds `c l` for `l = 0..q`, and `markedRootCheck_of_split`
recovers `markedRootCheck` from one weighted sum comparison `markedRootSplit` of the bounds. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def rootTerm (u q : ℕ) (p : Menu) (l : ℕ) : ℕ :=
  q.choose l * ((u-1)^(q-l) *
    FitMenu.sparsePass u 0 q p false false (Paired.Duty.start (Reuse.origin l)))

def rootTermsOk (u q : ℕ) (p : Menu) (c : ℕ → ℕ) : Bool :=
  (List.range (q+1)).all fun l => decide (rootTerm u q p l ≤ c l)

theorem rootSparseQ_le_split (u q : ℕ) (p : Menu) (c : ℕ → ℕ) (ok : rootTermsOk u q p c = true) :
    rootSparseQ u q p ≤ _root_.Uniform2754.LightCost.sumTo c (q+1) := by
  unfold rootTermsOk at ok
  rw [List.all_eq_true] at ok
  unfold rootSparseQ
  rw [lightSumTo_eq, lightSumTo_eq]
  refine Finset.sum_le_sum fun l hl => ?_
  have := of_decide_eq_true (ok l (List.mem_range.mpr (Finset.mem_range.mp hl)))
  exact this

theorem rowOk_mono (x x' w s : ℕ × ℕ) (a : ℕ) (hx : x.1 ≤ x'.1) (hd : x.2 = x'.2)
    (ok : rowOk x' w s a = true) : rowOk x w s a = true := by
  simp only [rowOk, decide_eq_true_eq] at ok ⊢
  rw [hd]
  refine ⟨ok.1, le_trans ?_ ok.2⟩
  have : 0 ≤ 10^15 := Nat.zero_le _
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx))

def markedRootSplit (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ) (i : Fin 3)
    (c : ℕ → ℕ) (a : ℕ) : Bool :=
  let u := Event.width i
  let q := t.val+1
  rowOk (_root_.Uniform2754.LightCost.sumTo c (q+1), u^q * advanceUnit u 0 q (H q))
    (billWeight t i.val) (stagePair 0) a

theorem markedRootCheck_of_split (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ) (i : Fin 3)
    (c : ℕ → ℕ) (a : ℕ)
    (terms : rootTermsOk (Event.width i) (t.val+1) (rootMenu (F.base i 6) (hits i)) c = true)
    (ok : F.markedRootSplit t hits i c a = true) :
    F.markedRootCheck t hits i a = true := by
  refine rowOk_mono
    (rootSparseQ (Event.width i) (t.val+1) (rootMenu (F.base i 6) (hits i)),
      (Event.width i)^(t.val+1) * advanceUnit (Event.width i) 0 (t.val+1) (H (t.val+1)))
    (_root_.Uniform2754.LightCost.sumTo c (t.val+1+1),
      (Event.width i)^(t.val+1) * advanceUnit (Event.width i) 0 (t.val+1) (H (t.val+1)))
    (billWeight t i.val) (stagePair 0) a
    (rootSparseQ_le_split (Event.width i) (t.val+1) (rootMenu (F.base i 6) (hits i)) c terms)
    rfl ?_
  exact ok

#print axioms rootSparseQ_le_split
#print axioms rowOk_mono
#print axioms markedRootCheck_of_split
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
