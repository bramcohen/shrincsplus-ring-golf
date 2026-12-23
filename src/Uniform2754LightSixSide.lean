import Uniform2754LightRootWord
import Uniform2754LightOriginSix

/-! UNTESTED. The six live words suffice within each slot. Read only the tags used by the two sides. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu


open _root_.Uniform2754.LightOriginFold (Reader sixSide)

def ReadsRoot (W : Reader) (k : ℕ) : Prop :=
  ∀ s ≤ k, ∀ h (t : Fin 4), h = true ∨ 2 ≤ t.val → W k s h t.val = rootWord k s h t

theorem sixSide_eq (p : Menu) (hits : ℕ → ℕ) (W : Reader) (k s : ℕ)
    (ok : ReadsRoot W k) (hs : s ≤ k) (h : Bool) :
    sixSide p hits W k s h = ∑ t : Fin 4,
      hits (4*slotGroupIndex s h + slotHitIndex k s t) *
        (rootWord k s h t * (p (slotGroupIndex s h) 0 ^ s * p (slotGroupIndex s h) 1 ^ (k-s))) := by
  have guard (z a : ℕ) : (if z = 0 then 0 else z*a) = z*a := by
    by_cases hz : z = 0 <;> simp [hz]
  have two : W k s h 2 = rootWord k s h 2 := ok s hs h 2 (Or.inr (by decide))
  have three : W k s h 3 = rootWord k s h 3 := ok s hs h 3 (Or.inr (by decide))
  simp only [sixSide, guard, lightFinFour]
  cases h
  · simp only [if_neg (by decide : ¬ false = true), slotGroupIndex, slotHitIndex,
      rootWord_false_low k s 0 (by decide), rootWord_false_low k s 1 (by decide),
      mul_zero, zero_mul, zero_add, two, three, Nat.add_mul, Nat.mul_assoc] <;> rfl
  · have zero : W k s true 0 = rootWord k s true 0 := ok s hs true 0 (Or.inl rfl)
    have one : W k s true 1 = rootWord k s true 1 := ok s hs true 1 (Or.inl rfl)
    simp only [↓reduceIte, if_true, slotGroupIndex, slotHitIndex,
      zero, one, two, three, Nat.add_mul, Nat.mul_assoc] <;> rfl

#print axioms sixSide_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
