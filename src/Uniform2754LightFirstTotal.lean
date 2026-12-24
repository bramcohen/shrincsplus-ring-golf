import Uniform2754LightMenuBill
import Uniform2754LightSourcePrices

/-! UNTESTED. Only row seven reads the first source. Other rows
retain their original chain and rounded units. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace TicketInputs

theorem total_le_firstAmounts (A : TicketInputs) (t : Fin 28) (cache : Window → ℕ)
    (checks : ∀ i, prefixAmount (t.val+1) (A.ordinary i 6) (A.wild i 6) A.first ≤
      prefixAmount (t.val+1) (A.ordinary i 6) (A.wild i 6) cache) :
    A.total t ≤ ({ A with first := cache } : TicketInputs).total t := by
  let B := { A with first := cache }
  have row (b j : ℕ) (hj : j < 3) : (A.bill t b j).2 ≤ (B.bill t b j).2 := by
    by_cases h : b = 7
    · subst b
      simp only [bill, autoBill]
      apply FitMenu.unit_mono
      simp only [ratio, B, dif_pos hj, ticketRatio, if_pos rfl, ↓reduceIte]
      exact ⟨checks ⟨j,hj⟩, rfl⟩
    · simp only [bill, autoBill, ratio, B, dif_pos hj, ticketRatio, if_neg h, le_refl]
  unfold total
  generalize List.range 24 = xs
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, le_refl]
  | cons j xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (row (j/3) (j%3) (Nat.mod_lt _ (by decide))) ih

theorem total_le_firstCache (A : TicketInputs) (t : Fin 28) (cache : Window → ℕ)
    (checks : ∀ k ≤ t.val+1, FitMenu.firstCacheSlice (t.val+1) A.first cache k = true) :
    A.total t ≤ ({ A with first := cache } : TicketInputs).total t := by
  exact A.total_le_firstAmounts t cache fun i =>
    FitMenu.firstCache_bound _ _ _ (A.ordinary i 6) (A.wild i 6) checks

#print axioms total_le_firstCache
end TicketInputs
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
