import Uniform2754LightWeightRoot
import Uniform2754LightPairedCaps
import Uniform2754LightArrivalRoot

/-! UNTESTED. Final transition from paired projections: the 24 root field caps read through `pairedPass` imply
`tableRootCaps`, given the reduced weight check `WeightRoot`. The windows of a root field cap have tag
`4 + 16 d`, so `ty = tz = 0`, which is all `WeightRoot.read` needs; `pairedPass_of_live` then turns the paired
pass into the sparse pass. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def pairedRootCaps (u q : ℕ) (base : Menu) (T : WeightTable) (W : Bool → WeightTable)
    (hits : ℕ → ℕ) :=
  (List.range 24).all fun n =>
    checkFieldCap q (1000 * advanceUnit u 1 q 1) base
      (fun h w => 999 * pairedPass u 1 q T (W h) w)
      (n/4) (16*(n%4)) (hits n)

theorem tableRootCaps_of_paired {u q : ℕ} {base prev : Menu} {T : WeightTable}
    {W : Bool → WeightTable} {hits : ℕ → ℕ}
    (arr : ∀ k ≤ q, arrivalSlice u 1 q T k = true)
    (weights : ∀ h, WeightRoot u 1 q prev h true (W h))
    (ok : pairedRootCaps u q base T W hits = true) :
    tableRootCaps u q base prev T hits = true := by
  simp only [tableRootCaps, pairedRootCaps, List.all_eq_true, List.mem_range] at ok ⊢
  intro n hn
  have hg : n/4 < 6 := by omega
  have ht : 16*(n%4) < 64 := by omega
  specialize ok n hn
  rw [checkFieldCap_iff _ _ _ _ _ _ _ hg ht, fit_tag_le_iff] at ok ⊢
  intro h w hw group key
  have cap := ok h w hw group key
  have bounds : w.tx < 4 ∧ w.ty < 4 ∧ w.tz < 4 := ⟨hw.2.1, hw.2.2.1, hw.2.2.2.1⟩
  have hty : w.ty = 0 := by
    unfold tag at key
    omega
  rw [pairedPass_of_live (p := prev) (i := h) (j := true) arr w hw
    (fun n hn e he _ => (weights h).read w hw hty n e hn he)] at cap
  rw [tablePass_of_slices u 1 q T arr prev h true w hw]
  exact cap

#print axioms tableRootCaps_of_paired
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
