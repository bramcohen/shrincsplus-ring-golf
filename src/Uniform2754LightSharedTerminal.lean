import Uniform2754LightNaturalTerminal
import Uniform2754LightSharedTotal

/-! UNTESTED. One mirror per load suffices. Each load can discharge
its local cache and sum separately before the final cap comparison. -/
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

def sharedBound (F : FittedLoad) (t : Fin 28) (cap : ℕ) : Prop :=
  ∃ (tags : FittedLoad.Tags) (slots extra hits : Fin 3 → ℕ → ℕ),
    (∀ i, F.SharedTail t tags slots extra hits i) ∧
    ((List.range 24).map fun j => F.sharedUnits t tags slots extra hits
      (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum ≤ cap * 10^6

theorem natural_terminal_of_shared (cuts : Thresholds)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (cap : Fin 28 → ℕ)
    (mirror : Fin 28 → ℕ → (Fin 3 → ℕ → Menu) → BankLoad)
    (eq : ∀ t d p, packed t d p = mirror t d p)
    (depth : Fin 28 → ℕ)
    (three : ((FittedLoad.three (base 2)).inputs 2).total 2 ≤ cap 2 * 10^6)
    (later : ∀ t : Fin 28, 3 ≤ t.val →
      let M := mirror t (depth t) (base t)
      let A := { M with cuts := if t.val ≤ 18 then settingsAt t else cuts }
      sharedBound (A.load t) t (cap t)) :
    dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, cap t : ℕ) : ℚ) / 10^9 := by
  refine natural_terminal_of_mirrors cuts flight base cap mirror eq (fun t _ => depth t) three ?_
  intro t lo
  let M := mirror t (depth t) (base t)
  let A := { M with cuts := if t.val ≤ 18 then settingsAt t else cuts }
  change ((A.load t).inputs t).total t ≤ cap t * 10^6
  have bound : sharedBound (A.load t) t (cap t) := later t lo
  obtain ⟨tags, slots, extra, hits, ok, total⟩ := bound
  rw [FittedLoad.sharedTotal_eq (A.load t) t tags slots extra hits ok]
  exact total

#print axioms natural_terminal_of_shared
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
