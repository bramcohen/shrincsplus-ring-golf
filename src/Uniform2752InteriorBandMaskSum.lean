import Uniform2752InteriorBandMasks
import Uniform2752InteriorBandTariff

/-! Recover the alternating subset sum from the tariff's list folds. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
open Finset Uniform2752InteriorBandTariff
set_option autoImplicit false

theorem bits (n a : ℕ) : (List.range n).countP a.testBit = (mask n a).card := by
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter,List.toFinset_range]
  rfl

private theorem subsum (a : ℕ) (l : List (ℕ × ℕ)) (s : ℤ) :
    l.foldl (fun t p => if a.testBit p.2 then t + (p.1 : ℤ) else t) s =
      s + (l.map (fun p => if a.testBit p.2 then (p.1 : ℤ) else 0)).sum := by
  induction l generalizing s with
  | nil => simp
  | cons p l ih => cases h : a.testBit p.2 <;> simp [ih,h,add_assoc]

theorem weight_sum (n a : ℕ) (v : ℕ → ℕ) :
    ((List.range n).map v).zipIdx.foldl
      (fun t p => if a.testBit p.2 then t + (p.1 : ℤ) else t) 0 =
    ((∑ i ∈ mask n a, v i : ℕ) : ℤ) := by
  rw [subsum,zero_add,mask,Nat.cast_sum,sum_filter,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  congr 1
  apply List.ext_getElem
  · simp
  intro i h h'
  simp

private theorem accumulate (l : List ℕ) (f : ℕ → ℤ) (s : ℤ) :
    l.foldl (fun t i => t + f i) s = s + (l.map f).sum := by
  induction l generalizing s with
  | nil => simp
  | cons p l ih => simp [ih,add_assoc]

theorem by_mask (n d : ℕ) (v : ℕ → ℕ) :
    onto ((List.range n).map v) d =
      ∑ A ∈ (range n).powerset, (-1 : ℤ)^(n - A.card) * ((∑ i ∈ A, v i : ℕ) : ℤ)^d := by
  unfold onto
  simp only [List.length_map,List.length_range,weight_sum,bits]
  rw [accumulate,zero_add,← all_masks,sum_image (unique_mask n),
    ← List.toFinset_range (2^n),List.sum_toFinset _ List.nodup_range]
  simp only [neg_one_pow_eq_ite,Nat.even_iff]

#print axioms by_mask
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
