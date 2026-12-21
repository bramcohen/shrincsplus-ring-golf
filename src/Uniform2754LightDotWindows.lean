import Uniform2754LightDotLoop

/-! UNTESTED. One Boolean for all windows.  `windowsAll q P` runs the seven nested loops over the window fields
(`k, x, y, z <= q`, `tx, ty, tz < 4`) and checks `P` on every window of the domain; `windowsAll_sound` turns
`windowsAll q P = true` into `P w = true` for every `domain q w`.  `terminalSource_of_windows` and
`firstSource_of_windows` apply it to the dot-loop comparison of `LightDotLoop`, so a single closed Boolean
discharges all window obligations of the b7 terminal and first sources.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section

def windowOk (q : ℕ) (w : Window) : Bool :=
  decide (w.k+w.x+w.y+w.z ≤ q) && decide (w.tx < 4) && decide (w.ty < 4) && decide (w.tz < 4) &&
    decide (w.x = 0 → w.tx = 0) && decide (w.y = 0 → w.ty = 0) && decide (w.z = 0 → w.tz = 0)

def windowsAll (q : ℕ) (P : Window → Bool) : Bool :=
  (List.range (q+1)).all fun k => (List.range (q+1)).all fun x => (List.range (q+1)).all fun y =>
    (List.range (q+1)).all fun z => (List.range 4).all fun tx => (List.range 4).all fun ty =>
      (List.range 4).all fun tz => !windowOk q ⟨k, x, y, z, tx, ty, tz⟩ || P ⟨k, x, y, z, tx, ty, tz⟩

theorem windowsAll_sound {q : ℕ} {P : Window → Bool} (h : windowsAll q P = true) (w : Window)
    (hw : domain q w) : P w = true := by
  rcases w with ⟨k, x, y, z, tx, ty, tz⟩
  obtain ⟨hv, a, b, c, d, e, f⟩ := hw
  have hv' : k+x+y+z ≤ q := hv
  have a' : tx < 4 := a
  have b' : ty < 4 := b
  have c' : tz < 4 := c
  have d' : x = 0 → tx = 0 := d
  have e' : y = 0 → ty = 0 := e
  have f' : z = 0 → tz = 0 := f
  have ok : windowOk q ⟨k, x, y, z, tx, ty, tz⟩ = true := by
    simp only [windowOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨hv', a'⟩, b'⟩, c'⟩, d'⟩, e'⟩, f'⟩
  simp only [windowsAll, List.all_eq_true, List.mem_range] at h
  have := h k (by omega) x (by omega) y (by omega) z (by omega) tx a' ty b' tz c'
  rw [ok] at this
  simpa using this

theorem terminalSource_of_windows (q : ℕ) (L : Bool → Window → ℕ)
    (h : windowsAll q (fun w => decide (∀ (i : Fin 3) (h : Bool),
      2^144 * dotLoop i q h false w ≤ (L h w / 3999) * vDen gridUnit q w (q-w.k-w.x) 0)) = true) :
    TerminalSource q L :=
  terminalSource_of_loop q L fun i h' w hw => of_decide_eq_true (windowsAll_sound h w hw) i h'

theorem firstSource_of_windows (q : ℕ) (L : Window → ℕ)
    (h : windowsAll q (fun w => decide (∀ i : Fin 3,
      2^144 * dotLoop i q false true w ≤ L w * vDen gridUnit q w (q-w.k-w.x) 0)) = true) :
    FirstSource q L :=
  firstSource_of_loop q L fun i w hw => of_decide_eq_true (windowsAll_sound h w hw) i

#print axioms windowsAll_sound
#print axioms terminalSource_of_windows
#print axioms firstSource_of_windows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
