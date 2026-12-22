import Uniform2754LightSharedCaps
import Uniform2754LightArrivalReuse

/-! UNTESTED. The same arrival lanes cover the 96 core and 48 remaining fields. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def arrivalCap (u q : ℕ) (base prev : Menu) (T : Window → ℕ → ℕ → ℕ)
    (g t a : ℕ) :=
  checkFieldCap q (1000 * advanceUnit u 2 q 1) base
    (fun h w => 999 * tablePass u 2 q prev h true w (T (firstZero w))) g t a

def arrivalTail (u q : ℕ) (base prev : Menu) (T : Window → ℕ → ℕ → ℕ)
    (slots extra : ℕ → ℕ) :=
  ((List.range 96).all fun n => arrivalCap u q base prev T (n/16) (4*(n%16)) (slots n)) &&
  ((List.range 48).all fun n => arrivalCap u q base prev T (n/8)
    (16*(n/2%4)+4*(n%2)+1) (extra n))

theorem arrivalTail_sound {u q : ℕ} {base prev : Menu} {T : Window → ℕ → ℕ → ℕ}
    {slots extra : ℕ → ℕ} (arr : ∀ k ≤ q, arrivalSlice u 2 q T k = true)
    (ok : arrivalTail u q base prev T slots extra = true) :
    checkTwoCaps u q base prev slots = true ∧ checkExtraCaps u q base prev extra = true := by
  have fieldOk (g t a : ℕ) (hg : g < 6) (ht : t < 64)
      (cap : arrivalCap u q base prev T g t a = true) :
      checkFieldCap q (1000 * advanceUnit u 2 q 1) base
        (fun h w => 999 * sparsePass u 2 q prev h true w) g t a = true := by
    unfold arrivalCap at cap
    rw [checkFieldCap_iff _ _ _ _ g t a hg ht, fit_tag_le_iff] at cap ⊢
    intro h w hw group key
    have here := cap h w hw group key
    rw [tablePass_of_slices u 2 q T arr prev h true w hw] at here
    exact here
  simp only [arrivalTail, Bool.and_eq_true, checkTwoCaps, checkExtraCaps,
    List.all_eq_true, List.mem_range] at ok ⊢
  exact ⟨fun n hn => fieldOk (n/16) (4*(n%16)) _ (by omega) (by omega) (ok.1 n hn),
    fun n hn => fieldOk (n/8) (16*(n/2%4)+4*(n%2)+1) _ (by omega) (by omega) (ok.2 n hn)⟩

#print axioms arrivalTail_sound
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
