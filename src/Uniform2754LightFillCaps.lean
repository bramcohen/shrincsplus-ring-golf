import Uniform2754LightTailSelection
import Uniform2754LightArrivalRoot

/-! UNTESTED. Reduce the two cap checks on the supplied digits. The canonical
completion only appears in the proof of the full certificate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem rootCaps_fill {u q : ℕ} {T : WeightTable} {base prev : Menu} {hits : ℕ → ℕ}
    (ok : tableRootCaps u q base prev T hits = true) :
    tableRootCaps u q base prev (fillArrival u 1 q (tailLimit 1) T) hits = true := by
  simp only [tableRootCaps, List.all_eq_true, List.mem_range] at ok ⊢
  intro n hn
  specialize ok n hn
  rw [checkFieldCap_iff _ _ _ _ (n/4) (16*(n%4)) _ (by omega) (by omega),
    fit_tag_le_iff] at ok ⊢
  intro h w hw group key
  rw [root_fill u q T w hw (n%4) key]
  exact ok h w hw group key

theorem arrivalTail_fill {u q : ℕ} {T : WeightTable} {base prev : Menu} {slots extra : ℕ → ℕ}
    (ok : arrivalTail u q base prev T slots extra = true) :
    arrivalTail u q base prev (fillArrival u 2 q (tailLimit 2) T) slots extra = true := by
  simp only [arrivalTail, Bool.and_eq_true, List.all_eq_true, List.mem_range, arrivalCap] at ok ⊢
  constructor
  · intro n hn
    have h := ok.1 n hn
    rw [checkFieldCap_iff _ _ _ _ (n/16) (4*(n%16)) _ (by omega) (by omega),
      fit_tag_le_iff] at h ⊢
    intro a w hw group key
    rw [tail_fill u q T w hw (Or.inl ⟨n%16, key⟩)]
    exact h a w hw group key
  · intro n hn
    have h := ok.2 n hn
    rw [checkFieldCap_iff _ _ _ _ (n/8) (16*(n/2%4)+4*(n%2)+1) _ (by omega) (by omega),
      fit_tag_le_iff] at h ⊢
    intro a w hw group key
    rw [tail_fill u q T w hw (Or.inr ⟨n/2%4, n%2, by omega, key⟩)]
    exact h a w hw group key

#print axioms rootCaps_fill
#print axioms arrivalTail_fill
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
