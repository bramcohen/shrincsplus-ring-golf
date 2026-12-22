import Uniform2754LightSplitRows
import Uniform2754LightProbePrefix
import Uniform2754LightNaturalTerminal

/-! UNTESTED. For each later row, a checked probe may supply just the
needed occupancy prefix at its own width. Only the cap arithmetic is
shared between the independent checks. -/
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

def splitProbe (F : FittedLoad) (t : Fin 28) (i : Fin 3) (b cap : ℕ) : Prop :=
  ∃ r, F.probeMatches r b i = true ∧ ({ F with base := r } : FittedLoad).splitRow t i b cap

theorem natural_terminal_of_split (cuts : Thresholds)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (base : Fin 28 → Fin 3 → ℕ → Menu)
    (rows : Fin 28 → ℕ → ℕ → ℕ) (cap : Fin 28 → ℕ)
    (mirror : Fin 28 → ℕ → (Fin 3 → ℕ → Menu) → BankLoad)
    (eq : ∀ t d p, packed t d p = mirror t d p)
    (three : ∀ b < 8, ∀ i < 3,
      (((FittedLoad.three (base 2)).inputs 2).bill 2 b i).2 ≤ rows 2 b i)
    (later : ∀ t : Fin 28, 3 ≤ t.val → ∀ b < 8, ∀ i : Fin 3, ∃ d : ℕ,
      let M := mirror t d (base t)
      let A := { M with cuts := if t.val ≤ 18 then settingsAt t else cuts }
      splitProbe (A.load t) t i b (rows t b i.val))
    (totals : ∀ t : Fin 28, 2 ≤ t.val →
      ((List.range 24).map fun j => rows t (j/3) (j%3)).sum ≤ cap t * 10^6) :
    dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, cap t : ℕ) : ℚ) / 10^9 := by
  refine natural_terminal_of_rows cuts flight 0 base rows cap
    (mixed_checked_of_mirrors cuts 0 base rows three ?_) totals
  intro t lo b hb j hj
  let i : Fin 3 := ⟨j,hj⟩
  obtain ⟨d, probe⟩ := later t lo b hb i
  let M := mirror t d (base t)
  let A := { M with cuts := if t.val ≤ 18 then settingsAt t else cuts }
  refine ⟨d, M, eq t d (base t), ?_⟩
  change splitProbe (A.load t) t i b (rows t b i.val) at probe
  obtain ⟨r, same, checked⟩ := probe
  change (((A.load t).inputs t).bill t b i.val).2 ≤ rows t b i.val
  rw [FittedLoad.bill_eq_of_probe _ r t b i same]
  exact FittedLoad.splitRow_bound hb checked

#print axioms natural_terminal_of_split
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
