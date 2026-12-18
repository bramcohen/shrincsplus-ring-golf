import Uniform2754ChainLateProofPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


theorem datedLimits (t r : ℕ) (d : ℤ) :
    (11 ≤ t-r → dated t r d ≤ 1) ∧ (10 ≤ t-r → dated t r d ≤ 2) ∧
    (9 ≤ t-r → dated t r d ≤ 4) ∧ (d.natAbs=1 → dated t r d ≤ 2) := by
  unfold dated
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · apply le_trans (min_le_right _ _)
    rw [show 11-(t-r) = 0 by omega,pow_zero]
  · apply le_trans (min_le_right _ _)
    exact Nat.pow_le_pow_right (n:=2) (j:=1) (by decide) (by omega)
  · apply le_trans (min_le_right _ _)
    exact Nat.pow_le_pow_right (n:=2) (j:=2) (by decide) (by omega)
  · apply le_trans (min_le_left _ _)
    simp [priorFee,h,baseFee]
    split <;> decide

theorem Population.expensive (v : Population k n j x) (a : Fin n) (t : ℚ)
    (ht : 2 ≤ t) (e : t < v.base a) :
    a ∈ v.R ∧ (v.d a).natAbs ≠ 1 ∧ j+1-v.r a < 10 ∧ (4 ≤ t → j+1-v.r a < 9) := by
  have z := v.all a
  simp only [mem_union] at z
  unfold Population.base datedRate at e
  split at e
  · linarith
  next hc =>
    split at e
    · linarith
    next hu =>
      have b : 2 < dated (j+1) (v.r a) (v.d a) := by exact_mod_cast ht.trans_lt e
      obtain ⟨_,l,m,u⟩ := datedLimits (j+1) (v.r a) (v.d a)
      refine ⟨by tauto, fun eq => (u eq).not_gt b,lt_of_not_ge fun h => (l h).not_gt b,?_⟩
      intro g
      have f : 4 < dated (j+1) (v.r a) (v.d a) := by exact_mod_cast g.trans_lt e
      exact lt_of_not_ge fun h => (m h).not_gt f

theorem Population.recent (v : Population k n j x) (a : Fin n) (e : 1 < v.base a) :
    a ∈ v.C ∨ (a ∈ v.R ∧ j+1-v.r a < 11) := by
  have z := v.all a
  simp only [mem_union] at z
  unfold Population.base datedRate at e
  split at e
  · exact .inl (by assumption)
  next hc =>
    split at e
    · exact (lt_irrefl _ e).elim
    next hu =>
      have b : 1 < dated (j+1) (v.r a) (v.d a) := by exact_mod_cast e
      exact .inr ⟨by tauto,lt_of_not_ge fun h => ((datedLimits _ _ _).1 h).not_gt b⟩
#print axioms Population.expensive
#print axioms Population.recent
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
