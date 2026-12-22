import Uniform2754LightThreeChainData

/-! UNTESTED. Row seven is free. The remaining comparisons can be reduced one width and stage at a time. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

theorem least_of_rowOk (x w s : ℕ × ℕ) (a : ℕ) (ok : rowOk x w s a = true) :
    leastUnit x w s ≤ a := by
  simp only [rowOk, decide_eq_true_eq] at ok
  unfold leastUnit
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul ok.1).mpr
  rw [Nat.succ_mul]
  omega

def threeCharge (base : Fin 3 → ℕ → Menu) (D : ThreeChainData base) (b : ℕ) (i : Fin 3) :=
  let u := Event.width i
  let A := (three base).inputs 2
  if b = 0 then (ticketRoot u 3 (rootMenu ((three base).base i 6) (D.hits i)),
    u^3 * advanceUnit u 0 3 (H 3))
  else if b = 6 then threeRatioSix base i
  else (prefixAmount 3 (A.ordinary i (b-1)) (A.wild i (b-1))
    (ticketPrice u b 3 (D.r i (6-b))), 2^192 * advanceUnit u b 3 (H 3))

theorem three_paid (base : Fin 3 → ℕ → Menu) (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S)
    (D : ThreeChainData base) (a : ℕ → Fin 3 → ℕ) (cap : ℕ)
    (rows : ∀ b < 7, ∀ i : Fin 3,
      rowOk (threeCharge base D b i) (billWeight 2 i.val) (stagePair b) (a b i) = true)
    (small : ((List.range 24).map fun j =>
      a (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum ≤ cap * 10^6) :
    BankLoad.LocalBudget 2 cap := by
  refine three_localBudget_of_data base neutral D cap
    (le_trans (list_sum_map_le _ _ _ ?_) small)
  intro j hj
  have lt := List.mem_range.mp hj
  generalize hb : j/3 = b
  by_cases last : b = 7
  · simp only [chainRowBound, last, if_neg (by decide : ¬ (7 : ℕ) = 0),
      if_neg (by decide : ¬ (7 : ℕ) = 6), if_pos rfl, Nat.zero_le]
  have paid := least_of_rowOk _ _ _ _ (rows b (by omega) ⟨j%3, Nat.mod_lt _ (by decide)⟩)
  by_cases h : b = 0
  · subst b
    simpa only [chainRowBound, threeCharge, if_pos rfl] using paid
  by_cases t : b = 6
  · subst b
    simpa only [chainRowBound, threeCharge, if_neg h, if_pos rfl] using paid
  simpa only [chainRowBound, threeCharge, if_neg h, if_neg t, if_neg last] using paid

#print axioms three_paid
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
