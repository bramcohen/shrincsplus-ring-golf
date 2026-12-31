import Uniform2752LargeSweepShort
import Uniform2752LargeSweepRates
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [DecidableEq X] [Fintype X]

def largeCoeff (B : Finset X) (U : Finset X) : ℚ :=
  ∑ x ∈ B, if U = {x} then 1 else 0

theorem large_acquire (B J : Finset X) (p : ℚ) :
    acquire (largeCoeff B) (fun _ => p) J =
      ∑ x ∈ B, if J ⊆ {x} then p else 0 := by
  unfold acquire largeCoeff
  rw [← sum_filter]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : J ⊆ {x}
  · rw [if_pos h,sum_eq_single_of_mem ({x} : Finset X) (mem_filter.mpr ⟨mem_univ _,h⟩)]
    · simp
    · intro U _ ne
      simp [ne]
  · rw [if_neg h]
    refine sum_eq_zero fun U hU => ?_
    have ne : U ≠ {x} := by
      intro eq
      subst U
      exact h (mem_filter.mp hU).2
    simp [ne]

theorem large_cost (B J : Finset X) (p : ℚ) :
    acquire (largeCoeff B) (fun _ => p) J =
      if J = ∅ then B.card * p else if Disjoint J B then 0 else
        if J.card = 1 then p else 0 := by
  rw [large_acquire]
  by_cases he : J = ∅
  · simp [he]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
  rw [if_neg he]
  by_cases hd : Disjoint J B
  · rw [if_pos hd]
    refine sum_eq_zero fun y hy => if_neg ?_
    intro hy'
    exact disjoint_left.mp hd hx ((mem_singleton.mp (hy' hx)).symm ▸ hy)
  rw [if_neg hd]
  by_cases hc : J.card = 1
  · obtain ⟨y,rfl⟩ := card_eq_one.mp hc
    have hy : y ∈ B := by simpa using hd
    simp [hy]
  · rw [if_neg hc]
    refine sum_eq_zero fun y hy => if_neg ?_
    intro hs
    have eq : J = {y} := Subset.antisymm hs (singleton_subset_iff.mpr
      (by rwa [← mem_singleton.mp (hs hx)]))
    exact hc (by simp [eq])
variable {X : Type} [DecidableEq X] [Fintype X]

def Markers.coeff (s : Markers X) (c : ℚ) (d : ℕ) (U : Finset X) :=
  largeCoeff s.big U + shortCoeff s.small s.weight d U / (2048*c)^d

theorem Markers.coeff_nonneg (s : Markers X) (c : ℚ) (d : ℕ) (hc : 0 ≤ c)
    (hw : ∀ x, 0 ≤ s.weight x) (U : Finset X) : 0 ≤ s.coeff c d U := by
  refine add_nonneg (sum_nonneg fun x _ => ?_) (div_nonneg ?_ (by positivity))
  · split <;> norm_num
  · unfold shortCoeff
    split
    · exact exact_nonneg _ hw _ _
    · exact le_rfl

theorem Markers.split (s : Markers X) (r c : ℚ) (d : ℕ) (J : Finset X) :
    acquire (s.coeff c d) (fun _ => r/2048) J =
      acquire (largeCoeff s.big) (fun _ => r/2048) J +
        acquire (shortCoeff s.small s.weight d) (fun _ => r/2048) J / (2048*c)^d := by
  unfold acquire
  rw [sum_div,← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases h : J ⊆ U <;> simp [h,coeff,add_mul,div_mul_eq_mul_div]

theorem Markers.large_unit (r c : ℚ) (d : ℕ) (hd : 0 < d) (hc : 0 < c) :
    r / 2048 = Markers.Y r c d / (2048*c)^d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Markers.Y,Nat.succ_sub_one,mul_pow,pow_succ (2048 : ℚ)]
  field_simp

theorem Markers.acquire_eq (s : Markers X) (r c : ℚ) (d : ℕ) (J : Finset X)
    (hd : 0 < d) (hc : 0 < c) (five : s.big.card = 5) (dis : Disjoint s.big s.small) :
    acquire (s.coeff c d) (fun _ => r/2048) J = s.price r c d J := by
  rw [s.split,large_cost,price,selected]
  by_cases h : Disjoint J s.big
  · have sub : J ⊆ s.small := fun x hx => s.full x (disjoint_left.mp h hx)
    rw [short_acquire _ _ _ _ _ sub]
    by_cases he : J = ∅
    · subst J
      simp only [if_true,five,Nat.cast_ofNat,N,V]
      rw [large_unit r c d hd hc,add_div,mul_div_assoc]
    · simp [h,he,V]
  · have ne : J ≠ ∅ := by intro eq; simp [eq] at h
    have zero : acquire (shortCoeff s.small s.weight d) (fun _ => r/2048) J = 0 := by
      refine sum_eq_zero fun U _ => ?_
      by_cases sub : J ⊆ U
      · have bad : ¬ U ⊆ s.small := fun hu => h (dis.symm.mono_left (sub.trans hu))
        simp [shortCoeff,bad]
      · simp [sub]
    rw [zero]
    by_cases one : J.card = 1 <;> simp [ne,h,one,large_unit r c d hd hc]

#print axioms Markers.acquire_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
