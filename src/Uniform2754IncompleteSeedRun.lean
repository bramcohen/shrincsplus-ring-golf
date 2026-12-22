import Uniform2754IncompleteSeedMass
import Uniform2754IncompleteTerminalOutcomes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
open _root_.Uniform2754.IncompleteLaw (spec32)

open EndWord
open _root_.Uniform2754.IncompleteWordZeta

def kept (p : ℕ → ℚ≥0) (S : ℕ) (r : Run) : ℚ≥0 :=
  ∑ m ∈ range 16, if selects (tableMask r m) (bits S) then p m * 2⁻¹ ^ spent r else 0

theorem run_kept (p : ℕ → ℚ≥0) (S : ℕ) (hS : S < 16) (r : Run) (hr : r.valid)
    (s : Bool) : zL (runLaw p r) S s = if survives r = s then kept p S r else 0 := by
  unfold zL runLaw
  have distribute (P : Prop) [Decidable P] (f : ℕ → ℚ≥0) :
      (if P then ∑ m ∈ range 16, f m else 0) =
      ∑ m ∈ range 16, if P then f m else 0 := by
    by_cases h : P <;> simp [h]
  simp only [kept,distribute]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have small := maskSmall hr (mem_range.mp hm)
  rw [sum_eq_single_of_mem (tableMask r m) (mem_range.mpr small)]
  · rw [selects_bits _ small S hS]
    by_cases e : survives r = s <;> simp [e]
  intro j _ hj
  simp [Ne.symm hj]

#print axioms run_kept
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
