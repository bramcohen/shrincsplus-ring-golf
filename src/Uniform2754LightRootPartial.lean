import Uniform2754LightPairedRoot

/-! UNTESTED. `tableRootCaps_of_paired` without the full arrival slice hypothesis: `pairedPass_table` equates the
paired pass with the table pass using only the live premise supplied by `WeightRoot.read`, so the reduced
arrival layouts can use it. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem tableRootCaps_of_partial {u q : ℕ} {base prev : Menu} {T : WeightTable}
    {W : Bool → WeightTable} {hits : ℕ → ℕ}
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
  rw [pairedPass_table (p := prev) (i := h) (j := true) w hw
    (fun n hn e he _ => (weights h).read w hw hty n e hn he)] at cap
  exact cap

#print axioms tableRootCaps_of_partial
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
