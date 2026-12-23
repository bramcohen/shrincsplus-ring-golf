import Uniform2754LightMixedLoads

/-! UNTESTED. Supply the terminal argument to WarmTail.batchedRetained
with naturalChecked and the ticket caps alone. This route uses the warm
owner's estimate instead of evaluating a second grid invoice. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

theorem natural_terminal_of_caps (cuts : Thresholds)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu) (cap : Fin 28 → ℕ)
    (bills : ∀ t : Fin 28, 2 ≤ t.val →
      ((mixedLoads cuts depth base t).inputs t).ceiling t ≤ cap t) :
    dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, cap t : ℕ) : ℚ) / 10^9 := by
  refine measuredBound.trans ?_
  rw [Nat.cast_sum, Finset.sum_div]
  refine sum_le_sum fun t _ => (joinedBound t).trans ?_
  by_cases lo : 2 ≤ t.val
  · refine ((mixed_valid cuts depth base t (flight t)).joined_le lo).trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast bills t lo) (by positivity)
  · rw [joined_small t (by omega)]
    positivity

theorem natural_terminal_of_rows (cuts : Thresholds)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (rows : Fin 28 → ℕ → ℕ → ℕ) (cap : Fin 28 → ℕ)
    (checked : ∀ t : Fin 28, 2 ≤ t.val → ∀ b < 8, ∀ i < 3,
      (((mixedLoads cuts depth base t).inputs t).bill t b i).2 ≤ rows t b i)
    (totals : ∀ t : Fin 28, 2 ≤ t.val →
      ((List.range 24).map fun j => rows t (j/3) (j%3)).sum ≤ cap t * 10^6) :
    dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, cap t : ℕ) : ℚ) / 10^9 :=
  natural_terminal_of_caps cuts flight depth base cap fun t lo =>
    TicketInputs.ceiling_of_rows ((mixedLoads cuts depth base t).inputs t)
      t (rows t) (cap t) (checked t lo) (totals t lo)

/-- Supply the mirror identity once. Only the dedicated load three total
and one sum of evaluated bills for each later load remain. -/
theorem natural_terminal_of_mirrors (cuts : Thresholds)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (cap : Fin 28 → ℕ)
    (mirror : Fin 28 → ℕ → (Fin 3 → ℕ → Menu) → BankLoad)
    (eq : ∀ t d p, packed t d p = mirror t d p)
    (depth : Fin 28 → ℕ → ℕ)
    (three : ((FittedLoad.three (base 2)).inputs 2).total 2 ≤ cap 2 * 10^6)
    (later : ∀ t : Fin 28, 3 ≤ t.val →
      ((List.range 24).map fun j =>
        let M := mirror t (depth t j) (base t)
        let A := { M with cuts := if t.val ≤ 18 then settingsAt t else cuts }
        (((A.load t).inputs t).bill t (j/3) (j%3)).2).sum ≤ cap t * 10^6) :
    dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, cap t : ℕ) : ℚ) / 10^9 := by
  refine natural_terminal_of_rows cuts flight 0 base
    (fun t b i => (((mixedLoads cuts 0 base t).inputs t).bill t b i).2)
    cap (fun _ _ _ _ _ _ => le_rfl) ?_
  apply mixed_totals_of_mirrors cuts 0 base cap three
  intro t lo
  exact ⟨depth t, fun j => mirror t (depth t j) (base t),
    fun j _ => eq t (depth t j) (base t), later t lo⟩

#print axioms natural_terminal_of_mirrors
#print axioms natural_terminal_of_caps
#print axioms natural_terminal_of_rows
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
