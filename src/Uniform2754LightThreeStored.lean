import Uniform2754LightThreeInner

/-! UNTESTED. Use the fitted occupancy columns directly. Only prices above column three are supplied. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

noncomputable def threeStored (base : Fin 3 → ℕ → Menu) (tags : Fin 3 → ℕ → Menu)
    (i : Fin 3) (m : ℕ) : Menu :=
  if m = 0 then groupMenu Lcap else
    fun g j => if j < 4 then (three base).base i m g j else tags i (m-1) g (j-4)

theorem threeStored_zero (base : Fin 3 → ℕ → Menu) (tags : Fin 3 → ℕ → Menu) :
    ∀ i, threeExtend base (threeStored base tags) i 0 = groupMenu Lcap := fun _ => rfl

theorem threeStored_same (base : Fin 3 → ℕ → Menu) (tags : Fin 3 → ℕ → Menu)
    (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S) :
    ∀ i, ∀ m ≤ 6, ∀ g, ∀ j < 4,
      threeExtend base (threeStored base tags) i m g j = ((three base).base i) m g j := by
  intro i m _ g j hj
  by_cases last : m = 6
  · subst m
    simp only [threeExtend, if_pos rfl, FitMenu.advanceMenu, FitMenu.fit, if_pos hj]
  rw [threeExtend, if_neg last]
  by_cases start : m = 0
  · subst m
    change groupMenu Lcap g j = max 1 (base i 0 g j)
    rw [groupMenu, if_pos hj, neutral i g j hj]
    exact (max_eq_right (by unfold S; exact Nat.one_le_two_pow)).symm
  rw [threeStored, if_neg start, if_pos hj]

#print axioms threeStored_zero
#print axioms threeStored_same

theorem threeExtend_ne (base : Fin 3 → ℕ → Menu) (r : Fin 3 → ℕ → Menu) (i : Fin 3) (m : ℕ)
    (h : m ≠ 6) : threeExtend base r i m = r i m := by
  unfold threeExtend
  rw [if_neg h]

#print axioms threeExtend_ne

noncomputable def threeStoredData (base : Fin 3 → ℕ → Menu) (tags : Fin 3 → ℕ → Menu)
    (hits : Fin 3 → ℕ → ℕ) (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S)
    (first : ∀ i, ∀ k ≤ 3,
      windowSlice 3 k (threeStageCheck (Event.width i) (threeStored base tags i 1)) = true)
    (middle : ∀ i, ∀ m, 1 ≤ m → m < 5 → ∀ k ≤ 3,
      windowSlice 3 k (threeInnerRow (Event.width i) (7-(m+1))
        (threeStored base tags i (m+1)) (threeStored base tags i m)) = true)
    (root : ∀ i, FitMenu.checkRootCaps (Event.width i) 3 ((three base).base i 6)
      (threeStored base tags i 5) (hits i) = true) : ThreeChainData base where
  r := threeExtend base (threeStored base tags)
  hits := hits
  zero := threeStored_zero base tags
  same := threeStored_same base tags neutral
  rowsSix := fun i k hk => by
    rw [threeExtend_ne base (threeStored base tags) i 1 (by decide)]
    exact first i k hk
  inner := fun i => threeExtend_inner base (threeStored base tags) i (middle i)
  checked := fun i => by
    rw [threeExtend_ne base (threeStored base tags) i 5 (by decide)]
    exact root i

#print axioms threeStoredData
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
