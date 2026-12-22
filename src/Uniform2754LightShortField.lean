import Uniform2754LightTagRange

/-! UNTESTED. Avoid scanning every count to find a group's entries. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2600000
namespace FitMenu

theorem group_peak_eq (q g : ℕ) (hg : g < 6) (f : ℕ → ℕ) :
    peak (fun k => if groupOf (decide (3 ≤ g)) k = g then f k else 0) (q+1) =
      peakRange (g%3) (groupEnd q g) f := by
  apply le_antisymm
  · apply (peak_le _ _ _).mpr
    intro k hk
    split
    · rename_i eq
      obtain ⟨lo, hi⟩ := (group_range q k g hg).mpr ⟨by omega, eq⟩
      exact (peakRange_le (g%3) (groupEnd q g) f _).mp le_rfl k lo hi
    · exact Nat.zero_le _
  · apply (peakRange_le _ _ _ _).mpr
    intro k lo hi
    obtain ⟨hk, eq⟩ := (group_range q k g hg).mp ⟨lo, hi⟩
    have h := (peak_le (fun k => if groupOf (decide (3 ≤ g)) k = g then f k else 0)
      (q+1) _).mp le_rfl k (by omega)
    rwa [if_pos eq] at h

def shortField (f : Bool → Window → ℕ) (q g j : ℕ) :=
  let h := decide (3 ≤ g)
  let t := j-4
  peakRange (g%3) (groupEnd q g) fun k =>
    peak (fun x => peak (fun y => peak (fun z =>
      let w : Window := ⟨k,x,y,z,t/16,t/4%4,t%4⟩
      if windowOk q w && decide (tag w = j) then f h w else 0)
      (q-k-x-y+1)) (q-k-x+1)) (q-k+1)

theorem shortField_eq (f : Bool → Window → ℕ) (q g j : ℕ) (hg : g < 6) :
    shortField f q g j = field f q g j := by
  unfold shortField field
  symm
  apply group_peak_eq q g hg

#print axioms shortField_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
