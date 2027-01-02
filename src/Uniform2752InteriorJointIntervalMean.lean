import Uniform2752InteriorJointOwnerProduct

/-! JointOwnerProduct2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch Law Sites
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {k : Fin 3} {q : ℕ} (I : Finset (Fin q)) (R : Core k)
  (f : Fin q → Fin (Event.width k) → ℚ)
local notation "widthQ" => (16*2^k.val : ℚ)
local notation "otherQ" => ((16*2^k.val-1 : ℕ) : ℚ)

theorem ownerCancel (a V : ℚ) :
    (((∏ l, avg (ownerTest I R f l)) * avg (coreTest (q := q) R a)) * V) *
      (widthQ^q * 2^200) =
    otherQ^(q-I.card) * ((a / (widthQ*2^44) * (∏ l, firstFactor I R f l) * V) * 2^200) := by
  rw [coreFactor]
  calc
    _ = ((∏ l, avg (ownerTest I R f l)) * widthQ^q) *
        (a / (widthQ*2^44) * V * 2^200) := by ring
    _ = _ := by rw [ownerProduct]; ring

theorem intervalMean (g : Draw q) (off : ∀ a r, centersAt k a r 0 ≠ I → g a r = 0)
    (a : ℚ) {T : Fin 11 → Type} [∀ i, Fintype (T i)] {J : Type} [Fintype J]
    (label : Outside k q → ∀ i, T i → Fin q)
    (inj : ∀ o i, Function.Injective (label o i))
    (test : ∀ i, Digit i → (T i → Digit i) → ℚ)
    (nn : ∀ i t v, 0 ≤ test i t v) (rest : Outside k q → ℚ)
    (vectors : ∀ o x r, Function.uncurry g ((splitAll k q).symm (o,x,r)) ≤
      (∏ i, test i (r i) (fun u => x (label o i u) i)) * rest o)
    (D : Intervals J (Fin q) 45)
    (w : GuardData k q → ∀ i, Bits (D.len i) → ℚ) (C : GuardData k q → ℚ)
    (turns : OriginalCover D rest w C)
    (owners : ∀ r, afterWords D w C r ≤
      (∏ l, ownerTest I R f l (r.1 l).1) * coreTest R a (splitOwners k q r).2) :
    startMean k I g ≤ a / (widthQ*2^44) * (∏ l, firstFactor I R f l) *
      ∏ i, avg (fun v : T i → Digit i => avg (fun t => test i t v)) := by
  have h := TapePrice.bound (TapePrice.intervals label inj test nn rest vectors
    D w C turns (ownerTest I R f) (coreTest R a) owners (ownerCancel I R f a _).le)
  rw [startsExact k I g off] at h
  exact (mul_le_mul_iff_left₀ (show (0:ℚ) < 2^200 by positivity)).mp
    ((mul_le_mul_iff_right₀ (startPos k (q-I.card))).mp h)

#print axioms ownerCancel
#print axioms intervalMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
