import Uniform2754LightNaturalTerminal
import Uniform2754LightProbeRows

/-! UNTESTED. Keep the special load-three route. Each higher-load ticket
can independently choose a mirror depth, sparse base and tag prefix. -/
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

/-- The load a probe row is read at; kept opaque so the statement never reduces the record. -/
@[irreducible] def probeLoad (cuts : Thresholds)
    (mirror : Fin 28 → ℕ → (Fin 3 → ℕ → Menu) → BankLoad)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (t : Fin 28) (d : ℕ) : BankLoad :=
  { mirror t d (base t) with cuts := if t.val ≤ 18 then settingsAt t else cuts }

theorem probeLoad_eq (cuts : Thresholds)
    (mirror : Fin 28 → ℕ → (Fin 3 → ℕ → Menu) → BankLoad)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (t : Fin 28) (d : ℕ) :
    probeLoad cuts mirror base t d =
      { mirror t d (base t) with cuts := if t.val ≤ 18 then settingsAt t else cuts } := by
  unfold probeLoad
  rfl

theorem mixed_checked_of_probes (cuts : Thresholds) (depth : ℕ)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (rows : Fin 28 → ℕ → ℕ → ℕ)
    (mirror : Fin 28 → ℕ → (Fin 3 → ℕ → Menu) → BankLoad)
    (eq : ∀ t d p, packed t d p = mirror t d p)
    (three : ∀ b < 8, ∀ i < 3,
      (((FittedLoad.three (base 2)).inputs 2).bill 2 b i).2 ≤ rows 2 b i)
    (later : ∀ t : Fin 28, 3 ≤ t.val → ∀ b < 8, ∀ i < 3, ∃ d : ℕ,
      ((((probeLoad cuts mirror base t d).load t).inputs t).bill t b i).2 ≤ rows t b i) :
    ∀ t : Fin 28, 2 ≤ t.val → ∀ b < 8, ∀ i < 3,
      (((mixedLoads cuts depth base t).inputs t).bill t b i).2 ≤ rows t b i := by
  intro t lo b hb i hi
  unfold mixedLoads
  by_cases h : t = 2
  · subst t
    rw [if_pos rfl]
    exact three b hb i hi
  · have ne : t.val ≠ 2 := fun e => h (Fin.ext e)
    obtain ⟨d, bound⟩ := later t (by omega) b hb i hi
    rw [if_neg h, packedLoads_eq_mirror cuts depth base t d (mirror t d (base t)) (eq t d (base t)),
      ← probeLoad_eq cuts mirror base t d]
    exact bound

theorem natural_terminal_of_probes (cuts : Thresholds)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (base : Fin 28 → Fin 3 → ℕ → Menu)
    (rows : Fin 28 → ℕ → ℕ → ℕ) (cap : Fin 28 → ℕ)
    (mirror : Fin 28 → ℕ → (Fin 3 → ℕ → Menu) → BankLoad)
    (eq : ∀ t d p, packed t d p = mirror t d p)
    (three : ∀ b < 8, ∀ i < 3,
      (((FittedLoad.three (base 2)).inputs 2).bill 2 b i).2 ≤ rows 2 b i)
    (later : ∀ t : Fin 28, 3 ≤ t.val → ∀ b < 8, ∀ i : Fin 3, ∃ d : ℕ,
      ((probeLoad cuts mirror base t d).load t).ProbeRow t b i (rows t b i.val))
    (totals : ∀ t : Fin 28, 2 ≤ t.val →
      ((List.range 24).map fun j => rows t (j/3) (j%3)).sum ≤ cap t * 10^6) :
    dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, cap t : ℕ) : ℚ) / 10^9 := by
  have key : ∀ t : Fin 28, 3 ≤ t.val → ∀ b < 8, ∀ i < 3, ∃ d : ℕ,
      ((((probeLoad cuts mirror base t d).load t).inputs t).bill t b i).2 ≤ rows t b i := by
    intro t lo b hb j hj
    obtain ⟨d, row⟩ := later t lo b hb ⟨j, hj⟩
    have hrow : ((((probeLoad cuts mirror base t d).load t).inputs t).bill t b j).2 ≤ rows t b j :=
      FittedLoad.ProbeRow.bound (i := ⟨j, hj⟩) row
    exact ⟨d, hrow⟩
  exact natural_terminal_of_rows cuts flight 0 base rows cap
    (mixed_checked_of_probes cuts 0 base rows mirror eq three key) totals

#print axioms natural_terminal_of_probes
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
