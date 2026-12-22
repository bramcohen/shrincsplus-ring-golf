import Uniform2754LightArrivalTail
import Uniform2754LightWeightPass

/-! UNTESTED. Both flags read a common arrival table for the last shared menu. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def pairedTailCap (u q : ℕ) (base : Menu) (T : WeightTable) (W : Bool → WeightTable)
    (g t a : ℕ) :=
  checkFieldCap q (1000 * advanceUnit u 2 q 1) base
    (fun h w => 999 * pairedPass u 2 q T (W h) w) g t a

def pairedTail (u q : ℕ) (base : Menu) (T : WeightTable) (W : Bool → WeightTable)
    (slots extra : ℕ → ℕ) :=
  ((List.range 96).all fun n => pairedTailCap u q base T W (n/16) (4*(n%16)) (slots n)) &&
  ((List.range 48).all fun n => pairedTailCap u q base T W (n/8)
    (16*(n/2%4)+4*(n%2)+1) (extra n))

theorem arrivalTail_of_partial {u q : ℕ} {base prev : Menu} {T : WeightTable}
    {W : Bool → WeightTable} {slots extra : ℕ → ℕ}
    (weights : ∀ h, WeightValid u 2 q prev h true (W h))
    (ok : pairedTail u q base T W slots extra = true) :
    arrivalTail u q base prev T slots extra = true := by
  have fieldOk (g t a : ℕ) (hg : g < 6) (ht : t < 64)
      (cap : pairedTailCap u q base T W g t a = true) :
      arrivalCap u q base prev T g t a = true := by
    unfold pairedTailCap at cap
    unfold arrivalCap
    rw [checkFieldCap_iff _ _ _ _ g t a hg ht, fit_tag_le_iff] at cap ⊢
    intro h w hw group key
    have here := cap h w hw group key
    have eq : pairedPass u 2 q T (W h) w =
        tablePass u 2 q prev h true w (T (firstZero w)) :=
      pairedPass_table w hw (fun n hn e he _ => (weights h).read w hw n e hn he)
    rw [eq] at here
    exact here
  simp only [pairedTail, arrivalTail, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok ⊢
  exact ⟨fun n hn => fieldOk (n/16) (4*(n%16)) _ (by omega) (by omega) (ok.1 n hn),
    fun n hn => fieldOk (n/8) (16*(n/2%4)+4*(n%2)+1) _ (by omega) (by omega) (ok.2 n hn)⟩

theorem arrivalTail_of_paired {u q : ℕ} {base prev : Menu} {T : WeightTable}
    {W : Bool → WeightTable} {slots extra : ℕ → ℕ}
    (arr : ∀ k ≤ q, arrivalSlice u 2 q T k = true)
    (weights : ∀ h, WeightValid u 2 q prev h true (W h))
    (ok : pairedTail u q base T W slots extra = true) :
    arrivalTail u q base prev T slots extra = true := by
  exact arrivalTail_of_partial weights ok

#print axioms arrivalTail_of_partial
#print axioms arrivalTail_of_paired
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
