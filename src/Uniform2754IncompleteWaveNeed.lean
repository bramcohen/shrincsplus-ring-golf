import Uniform2754IncompleteWaveExclude
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
abbrev slotShape (inner : Bool) (i t b : ℕ) :=
  _root_.Uniform2754.IncompleteSlots.shape capacity28 inner i t 28 b

def allowanceAt (inner : Bool) (t : ℕ) :=
  if inner then capacity28 28 (t+10) 256 else outerAllowance t

theorem lastLe (inner : Bool) (i t b : ℕ) : (slotShape inner i t b).1 ≤ 8 := by
  simp only [slotShape,_root_.Uniform2754.IncompleteSlots.shape]
  split_ifs <;> simp

theorem needEq (inner : Bool) (i t b : ℕ) (hi : inner = true → i < 4) :
    let z := slotShape inner i t b
    z.2.1 = (spanUnits inner : ℤ) - (allowanceAt inner t : ℤ) -
      ↑(28 * grantEach z.1 + b * (2^i - grantEach z.1 : ℕ) : ℕ) := by
  cases inner
  · simp only [slotShape,_root_.Uniform2754.IncompleteSlots.shape,spanUnits,allowanceAt,
      outerAllowance,grantEach,Bool.false_eq_true,↓reduceIte]
    push_cast
    ring
  have u := hi rfl
  interval_cases i <;>
    norm_num [slotShape,_root_.Uniform2754.IncompleteSlots.shape,spanUnits,allowanceAt,grantEach]
  ring

theorem needLe (inner : Bool) (i t b : ℕ) (hi : inner = true → i < 4)
    (level : Fin n → ℕ) (A : Finset (Fin n)) (small : n ≤ 28) (used : Aᶜ.card ≤ b)
    (limit : ∀ a ∉ A, widthAt h (level a) ≤ stretch h * 2^i)
    (area : stretch h * (spanUnits inner - allowanceAt inner t) ≤ ∑ a, widthAt h (level a)) :
    (slotShape inner i t b).2.1 ≤ (↑(∑ a ∈ A, net (slotShape inner i t b).1 (level a)) : ℤ) := by
  let d := grantEach (slotShape inner i t b).1
  have upper := exclusionLe (lastLe inner i t b) h 28 b (2^i-d) level A small used
    (fun a out => (limit a out).trans (Nat.mul_le_mul_left _ (by unfold d; omega)))
  have pos : 0 < stretch h := by unfold stretch; split <;> decide
  have s := Nat.le_of_mul_le_mul_left (area.trans upper) pos
  unfold d at s
  rw [needEq inner i t b hi]
  omega

#print axioms needLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
