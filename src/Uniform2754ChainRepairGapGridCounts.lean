import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card

/-! Counting one circular interval of slots in a generation. Endpoints are counted
separately because each has half the weight of an interior slot. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
open Finset

def clipCount (n t : ℤ) := max 0 (min (n-1) t)

def insideCount (n x l : ℤ) : ℕ :=
  if 2049 ≤ l then (n-1).toNat
  else (clipCount n (x+l-1) - clipCount n (x-1) + clipCount n (x+l-2049-1)).toNat

def endCount (n x l : ℤ) : ℕ :=
  if 2049 ≤ l then 2
  else (if x=0 then 1 else 0) + (if x≤n ∧ n<x+l then 1 else 0) +
       (if 2049<x+l then 1 else 0) + (if 2049+n<x+l then 1 else 0)

variable {n x l : ℤ}

private theorem hit (hx : 0 ≤ x) (ux : x < 2049) {z : ℤ} (hz : 0 ≤ z) (uz : z < 2049) :
    (z-x)%2049 < l ↔ (x ≤ z ∧ z < x+l) ∨ (z < x ∧ 2049+z < x+l) := by
  omega

theorem insideCount_eq (hn : 0 < n) (un : n ≤ 1024) (hx : 0 ≤ x) (ux : x < 2049)
    (hl : 0 < l) :
    ((Ioo 0 n).filter fun z => (z-x)%2049 < l).card = insideCount n x l := by
  unfold insideCount
  split
  · rw [filter_true_of_mem (fun z _ => by omega),Int.card_Ioo]
    omega
  have eq : ((Ioo 0 n).filter fun z => (z-x)%2049 < l) =
      Ico (max 1 x) (min n (x+l)) ∪ Ico 1 (min n (x+l-2049)) := by
    ext z
    simp only [mem_filter,mem_Ioo,mem_union,mem_Ico]
    by_cases hz : 0 < z ∧ z < n
    · rw [hit hx ux (by omega : 0 ≤ z) (by omega)]
      omega
    · omega
  rw [eq,card_union_of_disjoint,Int.card_Ico,Int.card_Ico]
  · unfold clipCount
    omega
  · exact disjoint_left.mpr fun z a b => by
      rw [mem_Ico] at a b
      omega

theorem endCount_eq (hn : 0 < n) (un : n ≤ 1024) (hx : 0 ≤ x) (ux : x < 2049)
    (hl : 0 < l) :
    (if (0-x)%2049 < l then 1 else 0) + (if (n-x)%2049 < l then 1 else 0) =
      endCount n x l := by
  unfold endCount
  by_cases big : 2049 ≤ l
  · rw [if_pos big,if_pos (by omega),if_pos (by omega)]
  rw [if_neg big]
  simp only [hit hx ux (le_refl 0) (by decide), hit hx ux hn.le (by omega)]
  split_ifs <;> omega

theorem hitSum (hn : 0 < n) (un : n ≤ 1024) (hx : 0 ≤ x) (ux : x < 2049)
    (hl : 0 < l) (a b : ℚ) :
    (∑ z ∈ Icc 0 n, if (z-x)%2049 < l then (if z=0 ∨ z=n then b else a) else 0) =
      (insideCount n x l : ℚ) * a + (endCount n x l : ℚ) * b := by
  have eq : Icc (0 : ℤ) n = insert 0 (insert n (Ioo 0 n)) := by
    ext y
    simp only [mem_Icc,mem_insert,mem_Ioo]
    omega
  rw [eq,sum_insert (by simp [hn.ne]),sum_insert (by simp)]
  have h : (∑ z ∈ Ioo 0 n, if (z-x)%2049 < l then (if z=0 ∨ z=n then b else a) else 0) =
      (insideCount n x l : ℚ) * a := by
    rw [← sum_filter,← insideCount_eq hn un hx ux hl,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun z hz => if_neg (by
      have := mem_Ioo.mp (mem_filter.mp hz).1
      omega)
  rw [h,← endCount_eq hn un hx ux hl,if_pos (Or.inl rfl),if_pos (Or.inr rfl)]
  split_ifs <;> simp only [Nat.cast_add,Nat.cast_zero,Nat.cast_one,add_mul,one_mul,zero_mul,zero_add,add_zero] <;> ac_rfl

#print axioms hitSum
#print axioms insideCount_eq
#print axioms endCount_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
