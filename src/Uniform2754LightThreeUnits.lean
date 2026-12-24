import Uniform2754LightThreeSupplied
import Uniform2754LightAutoUnits

/-! UNTESTED. The root uses sparse hits, the five middle rows use stored menus and the final row is independent of both. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


def storedRatio (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (b : ℕ) (i : Fin 3) : ℕ × ℕ :=
  let u := Event.width i
  if b = 0 then
    (rootSparse u (rootMenu ((three base).base i 6) (hits i)), u^3 * advanceUnit u 0 3 (H 3))
  else if b = 6 then threeRatioSix sixBase i
  else middleCharge b i (threeStored base tags i (6-b))

def storedUnits (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (b : ℕ) (i : Fin 3) :=
  leastUnit (storedRatio base tags hits b i) (billWeight 2 i.val) (stagePair b)

theorem storedRatio_zero (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ) (i : Fin 3) :
    storedRatio base tags hits 0 i =
      (rootSparse (Event.width i) (rootMenu ((three base).base i 6) (hits i)),
        (Event.width i)^3 * advanceUnit (Event.width i) 0 3 (H 3)) := by
  unfold storedRatio
  exact if_pos rfl

theorem storedRatio_den (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (b : ℕ) (hb : b < 7) (i : Fin 3) : 0 < (storedRatio base tags hits b i).2 := by
  have hd := ticketRatio_pos i 3 (fun _ => 0) (fun _ => groupMenu Lcap) (fun _ _ => 0)
    (fun _ _ => 0) b (by omega)
  by_cases root : b = 0
  · subst root
    rw [storedRatio_zero]
    exact hd
  by_cases last : b = 6
  · subst last
    simp only [storedRatio, if_neg root, if_pos rfl]
    exact hd
  · simp only [storedRatio, if_neg root, if_neg last]
    unfold ticketRatio at hd
    rw [if_neg (show b ≠ 7 by omega), if_neg root] at hd
    exact hd

theorem storedPaid (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (b : ℕ) (hb : b < 7) (i : Fin 3) :
    rowOk (storedRatio base tags hits b i) (billWeight 2 i.val) (stagePair b)
      (storedUnits base tags hits b i) = true := by
  refine rowOk_leastUnit (storedRatio base tags hits b i) (billWeight 2 i.val)
    (stagePair b) ?_ ?_ (stagePair_den_pos b)
  · exact storedRatio_den base tags hits b hb i
  · rw [billWeight, dif_pos i.isLt]
    exact (Load.commonPrice i 2 * Load.unitCap i * 10^6).den_pos

theorem storedRows (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ) :
    (∀ i, rootRow (Event.width i) (hits i) ((three base).base i 6) i
      (storedUnits base tags hits 0 i) = true) ∧
    (∀ i, middleStrip base tags (storedUnits base tags hits) i = true) ∧
    sixChecks (storedUnits base tags hits 6) = true := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have h := storedPaid base tags hits 0 (by decide) i
    rw [storedRatio_zero] at h
    exact h
  · intro i
    apply (middleStrip_iff _ _ _ _).mpr
    intro b lo hi
    simpa only [middleCheck, threeExtend, if_neg (show 6-b ≠ 6 by omega), storedRatio,
      if_neg (show b ≠ 0 by omega), if_neg (show b ≠ 6 by omega)] using storedPaid base tags hits b (by omega) i
  · simp only [sixChecks, Bool.and_eq_true]
    exact ⟨⟨storedPaid base tags hits 6 (by decide) 0, storedPaid base tags hits 6 (by decide) 1⟩, storedPaid base tags hits 6 (by decide) 2⟩

#print axioms storedRows
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
