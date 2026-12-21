import Uniform2754LightSparseDot

/-! UNTESTED. Split the window checks by k, enumerating only legal tuples.
The split depth changes the arithmetic evaluation but not the source bound. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section

def tagRangeSize (x : ℕ) := if x = 0 then 1 else 4

private theorem tag_lt_size {x t : ℕ} (ht : t < 4) (hz : x = 0 → t = 0) :
    t < tagRangeSize x := by
  by_cases h : x = 0
  · simp [tagRangeSize, h, hz h]
  · simpa [tagRangeSize, h] using ht

def windowSlice (q k : ℕ) (P : Window → Bool) : Bool :=
  (List.range (q-k+1)).all fun x =>
  (List.range (q-k-x+1)).all fun y =>
  (List.range (q-k-x-y+1)).all fun z =>
  (List.range (tagRangeSize x)).all fun tx =>
  (List.range (tagRangeSize y)).all fun ty =>
  (List.range (tagRangeSize z)).all fun tz => P ⟨k, x, y, z, tx, ty, tz⟩

theorem windowSlice_sound {q : ℕ} {P : Window → Bool}
    (slices : ∀ k ≤ q, windowSlice q k P = true) (w : Window) (hw : domain q w) :
    P w = true := by
  rcases w with ⟨k, x, y, z, tx, ty, tz⟩
  obtain ⟨hv, a, b, c, d, e, f⟩ := hw
  have hv' : k+x+y+z ≤ q := hv
  have hs := slices k (by omega)
  simp only [windowSlice, List.all_eq_true, List.mem_range] at hs
  exact hs x (by omega) y (by omega) z (by omega)
    tx (tag_lt_size a d) ty (tag_lt_size b e) tz (tag_lt_size c f)

theorem terminalSource_of_splitSlices (depth q : ℕ) (L : Bool → Window → ℕ)
    (slices : ∀ k ≤ q, windowSlice q k (fun w => decide (∀ (i : Fin 3) (h : Bool),
      2^144 * splitDot depth i q h false w ≤ (L h w / 3999) * vDen gridUnit q w (q-w.k-w.x) 0)) = true) :
    TerminalSource q L := by
  apply terminalSource_of_loop
  intro i h w hw
  rw [← sparseDot_eq, ← splitDot_eq depth]
  exact of_decide_eq_true (windowSlice_sound slices w hw) i h

theorem firstSource_of_splitSlices (depth q : ℕ) (L : Window → ℕ)
    (slices : ∀ k ≤ q, windowSlice q k (fun w => decide (∀ i : Fin 3,
      2^144 * splitDot depth i q false true w ≤ L w * vDen gridUnit q w (q-w.k-w.x) 0)) = true) :
    FirstSource q L := by
  apply firstSource_of_loop
  intro i w hw
  rw [← sparseDot_eq, ← splitDot_eq depth]
  exact of_decide_eq_true (windowSlice_sound slices w hw) i

#print axioms terminalSource_of_splitSlices
#print axioms firstSource_of_splitSlices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
