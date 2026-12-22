import Uniform2754LightNaturalTerminal

/-! UNTESTED. A completed load exposes only its index and allowance.
The assembly proof never reduces a menu or a mirror implementation. -/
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

def LocalBudget (t : Fin 28) (cap : ℕ) : Prop :=
  joined t ≤ (cap : ℚ) / 10^9

theorem localBudget_of_total {t : Fin 28} {F : FittedLoad} {cap : ℕ}
    (lo : 2 ≤ t.val) (valid : F.Unpacked t)
    (total : (F.inputs t).total t ≤ cap * 10^6) : LocalBudget t cap := by
  have bound : (F.inputs t).ceiling t ≤ cap := by
    unfold TicketInputs.ceiling
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by decide : 0 < 10^6), Nat.succ_mul]
    omega
  exact (valid.joined_le lo).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity))

theorem natural_terminal_of_local (cap : Fin 28 → ℕ)
    (loads : ∀ t : Fin 28, 2 ≤ t.val → LocalBudget t (cap t)) :
    dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, cap t : ℕ) : ℚ) / 10^9 := by
  refine measuredBound.trans ?_
  rw [Nat.cast_sum, Finset.sum_div]
  refine sum_le_sum fun t _ => (joinedBound t).trans ?_
  by_cases lo : 2 ≤ t.val
  · exact loads t lo
  · rw [joined_small t (by omega)]
    positivity

#print axioms localBudget_of_total
#print axioms natural_terminal_of_local
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
