import Uniform2754LightMirrorSlices

/-! UNTESTED. A proposed limit becomes a source only after the
fee bound, mirror identities and all window slices are supplied. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section

inductive PackedFirst (q : ℕ) (L : Window → ℕ) : Prop where
  | checked (depth : ℕ) (hq : q ≤ 28)
      (T : FeeTable) (M : Fin 3 → CellMirrors) (wit : Fin 3 → Window → ℕ → RowWitness)
      (fees : FeeTableBound gridUnit q false T)
      (valid : ∀ i, (M i).Valid T i q false true)
      (slices : ∀ i, ∀ k ≤ q, mirrorSlice depth i q false true (M i) L (wit i) k = true)

theorem PackedFirst.source {q : ℕ} {L : Window → ℕ} (ok : PackedFirst q L) :
    FirstSource q L := by
  cases ok with
  | checked depth hq T M wit fees valid slices =>
    exact firstSource_of_mirrorSlices depth q hq L T M wit fees valid slices

inductive PackedTerminal (q : ℕ) (L : Bool → Window → ℕ) : Prop where
  | checked (depth : ℕ) (hq : q ≤ 28)
      (T : Bool → FeeTable) (M : Fin 3 → Bool → CellMirrors)
      (wit : Fin 3 → Bool → Window → ℕ → RowWitness)
      (fees : ∀ h, FeeTableBound gridUnit q h (T h))
      (valid : ∀ i h, (M i h).Valid (T h) i q h false)
      (slices : ∀ i h, ∀ k ≤ q,
        mirrorSlice depth i q h false (M i h) (fun w => L h w / 3999) (wit i h) k = true)

theorem PackedTerminal.source {q : ℕ} {L : Bool → Window → ℕ} (ok : PackedTerminal q L) :
    TerminalSource q L := by
  cases ok with
  | checked depth hq T M wit fees valid slices =>
    exact terminalSource_of_mirrorSlices depth q hq L T M wit fees valid slices

#print axioms PackedFirst.source
#print axioms PackedTerminal.source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
