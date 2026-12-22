import Uniform2754LightSharedTerminal
import Uniform2754LightCapTotal

/-! UNTESTED. Choose the cheaper rounded comparison where there is
room. Tight loads can use exact shared tables without changing any
other load or the final sum. -/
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

def roundedBound (F : FittedLoad) (t : Fin 28) (cap : ℕ) : Prop :=
  ∃ (tags : FittedLoad.Tags) (hits : Fin 3 → ℕ → ℕ),
    (∀ i, F.CompactCaps t tags hits i) ∧
    ((List.range 24).map fun j => F.compactUnits t tags hits
      (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum ≤ cap * 10^6

theorem hybrid_total {F : FittedLoad} {t : Fin 28} {cap : ℕ}
    (ok : roundedBound F t cap ∨ sharedBound F t cap) :
    (F.inputs t).total t ≤ cap * 10^6 := by
  rcases ok with ⟨tags, hits, cert, bound⟩ | ⟨tags, slots, extra, hits, cert, bound⟩
  · exact (F.total_le_compact t tags hits cert).trans bound
  · rw [F.sharedTotal_eq t tags slots extra hits cert]
    exact bound

theorem natural_terminal_of_hybrid (cuts : Thresholds)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (cap : Fin 28 → ℕ)
    (mirror : Fin 28 → ℕ → (Fin 3 → ℕ → Menu) → BankLoad)
    (eq : ∀ t d p, packed t d p = mirror t d p)
    (three : ((FittedLoad.three (base 2)).inputs 2).total 2 ≤ cap 2 * 10^6)
    (later : ∀ t : Fin 28, 3 ≤ t.val → ∃ d : ℕ,
      let M := mirror t d (base t)
      let A := { M with cuts := if t.val ≤ 18 then settingsAt t else cuts }
      roundedBound (A.load t) t (cap t) ∨ sharedBound (A.load t) t (cap t)) :
    dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, cap t : ℕ) : ℚ) / 10^9 := by
  refine natural_terminal_of_rows cuts flight 0 base
    (fun t b i => (((mixedLoads cuts 0 base t).inputs t).bill t b i).2)
    cap (fun _ _ _ _ _ _ => le_rfl) ?_
  apply mixed_totals_of_mirrors cuts 0 base cap three
  intro t lo
  obtain ⟨d, cert⟩ := later t lo
  let M := mirror t d (base t)
  let A := { M with cuts := if t.val ≤ 18 then settingsAt t else cuts }
  refine ⟨fun _ => d, fun _ => M, fun _ _ => eq t d (base t), ?_⟩
  exact hybrid_total (F := A.load t) (t := t) (cap := cap t) cert

#print axioms natural_terminal_of_hybrid
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
