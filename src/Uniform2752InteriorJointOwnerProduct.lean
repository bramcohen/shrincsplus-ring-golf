import Uniform2752InteriorJointStarts
import Uniform2752InteriorParamDraw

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

def ownerTest (l : Fin q) (x : Fin (Event.width k)) : ℚ :=
  if l ∈ I then if x = R.1 then 1 else 0 else if x = R.1 then 0 else f l x

def firstFactor (l : Fin q) : ℚ :=
  if l ∈ I then 1 else (∑ x, if x = R.1 then 0 else f l x) / otherQ

theorem ownerFactor (l : Fin q) :
    avg (ownerTest I R f l) * widthQ =
      (if l ∉ I then otherQ else 1) * firstFactor I R f l := by
  have ne : otherQ ≠ 0 := by simpa using (startPos k 1).ne'
  have size : (Fintype.card (Fin (Event.width k)) : ℚ) = widthQ := by simp [Event.width]
  rw [avg,size,div_mul_cancel₀ _ (by positivity)]
  by_cases h : l ∈ I
  · simp [ownerTest,firstFactor,h]
  simp only [ownerTest,firstFactor,h,if_false,not_false_eq_true,if_true]
  rw [mul_div_cancel₀ _ ne]

theorem ownerProduct :
    (∏ l, avg (ownerTest I R f l)) * widthQ^q =
      otherQ^(q-I.card) * ∏ l, firstFactor I R f l := by
  have c : (∏ _ : Fin q, widthQ) = widthQ^q := by simp
  have eq : (univ.filter (fun l : Fin q => l ∉ I)) = univ \ I := by ext; simp
  rw [← c,← prod_mul_distrib]
  simp_rw [ownerFactor]
  rw [prod_mul_distrib,← prod_filter,eq,prod_const,card_sdiff_of_subset (subset_univ I),
    card_univ,Fintype.card_fin]

def coreTest (a : ℚ) (x : Law.Columns k q) : ℚ := if x.2.1 = R then a else 0

theorem coreFactor (a : ℚ) :
    avg (coreTest (q := q) R a) = a / (widthQ*2^44) := by
  let g := fun x : Core k => if x = R then a else (0:ℚ)
  have e : avg (coreTest (q := q) R a) = avg g :=
    (avg_snd (X := Fin q → Column × Event.Other k) (fun x : NonVector k => g x.1)).trans
      (avg_fst (Y := Column × Event.Other k) g)
  rw [e,avg,coreSize]
  simp [g,Event.width]

#print axioms ownerFactor
#print axioms ownerProduct
#print axioms coreFactor
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
