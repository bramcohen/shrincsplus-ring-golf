import Uniform2754LightFittedThree
import Uniform2754LightPackedBudget

/-! UNTESTED. Specialize load three before evaluating the packed sources. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

def mixedLoads (cuts : Thresholds) (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (t : Fin 28) : FittedLoad :=
  if t = 2 then FittedLoad.three (base 2) else packedLoads cuts depth base t

/-- Keep the dedicated three-load check. Each later row can choose its own
mirror and evaluation depth without changing the plan or its grid cuts. -/
theorem mixed_checked_of_mirrors (cuts : Thresholds) (depth : ℕ)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (rows : Fin 28 → ℕ → ℕ → ℕ)
    (three : ∀ b < 8, ∀ i < 3,
      (((FittedLoad.three (base 2)).inputs 2).bill 2 b i).2 ≤ rows 2 b i)
    (later : ∀ t : Fin 28, 3 ≤ t.val → ∀ b < 8, ∀ i < 3,
      ∃ (d : ℕ) (M : BankLoad), packed t d (base t) = M ∧
        (((({ M with cuts := if t.val ≤ 18 then settingsAt t else cuts } : BankLoad).load t).inputs t).bill t b i).2 ≤
          rows t b i) :
    ∀ t : Fin 28, 2 ≤ t.val → ∀ b < 8, ∀ i < 3,
      (((mixedLoads cuts depth base t).inputs t).bill t b i).2 ≤ rows t b i := by
  intro t lo b hb i hi
  unfold mixedLoads
  by_cases h : t = 2
  · subst t
    rw [if_pos rfl]
    exact three b hb i hi
  · have ne : t.val ≠ 2 := fun eq => h (Fin.ext eq)
    obtain ⟨d, M, mirror, bound⟩ := later t (by omega) b hb i hi
    rw [if_neg h, packedLoads_eq_mirror cuts depth base t d M mirror]
    exact bound

#print axioms mixed_checked_of_mirrors

/-- Discharge the totals in ofBills without evaluating the original packed
sources. Each of the 24 summands may use a different split depth. -/
theorem mixed_totals_of_mirrors (cuts : Thresholds) (depth : ℕ)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (cap : Fin 28 → ℕ)
    (three : ((FittedLoad.three (base 2)).inputs 2).total 2 ≤ cap 2 * 10^6)
    (later : ∀ t : Fin 28, 3 ≤ t.val →
      ∃ (d : ℕ → ℕ) (M : ℕ → BankLoad),
        (∀ j < 24, packed t (d j) (base t) = M j) ∧
        ((List.range 24).map fun j =>
          let A := { (M j) with cuts := if t.val ≤ 18 then settingsAt t else cuts }
          (((A.load t).inputs t).bill t (j/3) (j%3)).2).sum ≤ cap t * 10^6) :
    ∀ t : Fin 28, 2 ≤ t.val →
      ((mixedLoads cuts depth base t).inputs t).total t ≤ cap t * 10^6 := by
  intro t lo
  unfold mixedLoads
  by_cases h : t = 2
  · subst t
    rw [if_pos rfl]
    exact three
  · have ne : t.val ≠ 2 := fun eq => h (Fin.ext eq)
    obtain ⟨d, M, mirror, bound⟩ := later t (by omega)
    rw [if_neg h, TicketInputs.total]
    refine le_trans (le_of_eq ?_) bound
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    rw [packedLoads_eq_mirror cuts depth base t (d j) (M j)
      (mirror j (List.mem_range.mp hj))]

#print axioms mixed_totals_of_mirrors

theorem mixed_valid (cuts : Thresholds) (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (t : Fin 28) (flight : 19 ≤ t.val → Reuse.Check grid cuts t) :
    (mixedLoads cuts depth base t).Unpacked t := by
  unfold mixedLoads
  by_cases h : t = 2
  · rw [if_pos h]
    subst t
    have ok := FittedLoad.three_valid (base 2)
    exact ⟨ok.first, ok.terminal, ok.bases, ok.saved, ok.flight⟩
  · rw [if_neg h]
    exact packedAt_valid cuts depth (base t) t flight

open PhysicalSum.ChainRim.Temperature (Current)

/-- A load may use a mirror implementation or a certified cache.
Only its own ceiling comparison needs to reduce the chosen bank. -/
theorem retained_of_bank_caps {budget : ℚ} (now : Current)
    {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y)
    (base3 : Fin 3 → ℕ → Menu) (A : Fin 28 → BankLoad) (cap : Fin 28 → ℕ)
    (valid : ∀ t : Fin 28, 3 ≤ t.val → (A t).Valid (t.val+1))
    (pos : ∀ t : Fin 28, 3 ≤ t.val → ∀ i, ∀ m ≤ 6, FitMenu.Positive ((A t).bases i m))
    (saved : ∀ t : Fin 28, 3 ≤ t.val → t.val ≤ 18 → (A t).cuts = settingsAt t)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid (A t).cuts t)
    (three : ((FittedLoad.three base3).inputs 2).ceiling 2 ≤ cap 2)
    (bills : ∀ t : Fin 28, 3 ≤ t.val → (((A t).load t).inputs t).ceiling t ≤ cap t)
    (room : GridInvoice.charge grid K Y + ((∑ t, cap t : ℕ) : ℚ) / 10^9 ≤ budget) :
    (∑ i : Fin 26, retainedAt i) ≤ budget + 123/1000 := by
  let F := fun t : Fin 28 => if t = 2 then FittedLoad.three base3 else (A t).load t
  have ready (t : Fin 28) (lo : 2 ≤ t.val) :
      (F t).Unpacked t ∧ ((F t).inputs t).ceiling t ≤ cap t := by
    by_cases h : t = 2
    · subst t
      have ok := FittedLoad.three_valid base3
      simp only [F, if_pos rfl, ↓reduceIte]
      exact ⟨⟨ok.first, ok.terminal, ok.bases, ok.saved, ok.flight⟩, three⟩
    · have large : 3 ≤ t.val := by
        have ne : t.val ≠ 2 := fun eq => h (Fin.ext eq)
        omega
      simp only [F, if_neg h]
      exact ⟨(valid t large).unpacked (t := t) (pos t large) (saved t large) (flight t),
        bills t large⟩
  have pooled : FittedLoad.pooledCeiling F ≤ ∑ t, cap t := by
    unfold FittedLoad.pooledCeiling
    refine sum_le_sum fun t _ => ?_
    split
    · rename_i lo
      exact (ready t lo).2
    · exact Nat.zero_le _
  refine FittedLoad.retained_unpacked now good F (fun t lo => (ready t lo).1)
    (le_trans (add_le_add le_rfl ?_) room)
  exact div_le_div_of_nonneg_right (by exact_mod_cast pooled) (by positivity)

#print axioms retained_of_bank_caps
#print axioms mixed_valid
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
