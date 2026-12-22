import Uniform2754OrderedNet

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000


/-- Extra charge before weighting, confined to the six early dates. -/
abbrev Delta := Fin 3 → ℕ → ℕ → Fin 9 → ℚ

variable (δ : Delta)

def revised (p : Delta) (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  p k n j m + δ k n j m

def deltaTotal : ℚ :=
  ∑ k : Fin 3, ∑ i ∈ range 98,
    if AtBy fineDest k i then
      weightBy fineDest k i * ∑ j ∈ Ico 26 32, ∑ m, δ k (i+1) j m
    else 0

theorem revised_part (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ) (k : Fin 3) (n a b : ℕ)
    (hb : b ≤ 44) (gap : ℕ → ℚ) :
    partBill a b (revised δ p k n) gap =
    partBill a b (p k n) gap + ∑ j ∈ Ico a b, ∑ m, δ k n j m := by
  have days : (range 44).filter (fun j => a ≤ j ∧ j < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  unfold partBill
  rw [Fin.sum_univ_eq_sum_range (fun j => if a ≤ j ∧ j < b then
      (∑ m,revised δ p k n j m) + (if j < 34 then gap j else 0) else 0) 44,
    Fin.sum_univ_eq_sum_range (fun j => if a ≤ j ∧ j < b then
      (∑ m,p k n j m) + (if j < 34 then gap j else 0) else 0) 44,
    ← sum_filter,← sum_filter,days,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [revised,sum_add_distrib]
  ring

theorem revised_program (G : Fin 3 → ℕ → ℕ) (p pF : Delta)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ) :
    programFine G p (revised δ pF) last lastF =
      programFine G p pF last lastF + deltaTotal δ := by
  unfold programFine programBy deltaTotal
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [revised_part _ _ _ _ 26 32 (by decide)]
  by_cases h : AtBy fineDest k i
  · rw [if_pos h, if_pos h, if_pos h, mul_add]
    ring
  simp only [if_neg h, add_zero]

#print axioms revised_program
end
end Uniform2754.PriceBridge.OrderedReserve
