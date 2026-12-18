import Alias29HeaderPattern
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
namespace Alias29.Header
set_option maxHeartbeats 600000
/-- Unscaled weights. Index zero denotes relative depth five. -/
structure Dual (q : ℕ) where
  w : ℕ → ℕ
  initial : 2*w 1 = w 0
  body : ∀ i < 29, 2*w (i+2) = w (i+1) + w (i+12)*q + (if i = 28 then w 40*q else 0)
  tail : ∀ i < 10, 2*w (30+i+1) = w (30+i)

variable {q : ℕ} (d : Dual q)

theorem telescope (B L : ℕ → ℕ)
    (he : ∀ i, B (i+1) + L i = 2*B i)
    (hl : ∀ i, L (11+i) ≤ B (i+1)*q)
    (ht : B 40 ≤ B 29*q) :
    d.w 0 * B 0 ≤ ∑ i ∈ range 11, d.w (i+1)*L i := by
  let a (i : ℕ) := d.w i*B i
  let b (i : ℕ) := d.w (i+1)*L i
  let c (i : ℕ) := (d.w (i+12)*q + (if i = 28 then d.w 40*q else 0))*B (i+1)
  let u (i : ℕ) := 2*d.w (i+1)*B i
  have ev (i : ℕ) : u i = a (i+1) + b i := by
    unfold u a b
    rw [← Nat.mul_add, he, Nat.mul_comm 2 _, Nat.mul_assoc]
  have lo : (∑ i ∈ range 40, u i) =
      (∑ i ∈ range 40, a i) + ∑ i ∈ range 29, c i := by
    have z : u 0 = a 0 := by unfold u a; rw [d.initial]
    have mid : (∑ i ∈ range 29, u (1+i)) =
        ∑ i ∈ range 29, (a (1+i) + c i) := by
      apply sum_congr rfl
      intro i hi
      unfold u a c
      rw [Nat.add_comm 1 i, d.body i (mem_range.mp hi), Nat.add_assoc, Nat.add_mul]
    have endpart : (∑ i ∈ range 10, u (30+i)) = ∑ i ∈ range 10, a (30+i) := by
      apply sum_congr rfl
      intro i hi
      unfold u a
      rw [d.tail i (mem_range.mp hi)]
    rw [sum_range_add (n:=30) (m:=10), sum_range_add (n:=30) (m:=10),
      sum_range_add (n:=1) (m:=29), sum_range_add (n:=1) (m:=29), mid, endpart,
      sum_add_distrib, sum_range_one, sum_range_one, z]
    omega
  have close : (∑ i ∈ range 29, b (11+i)) + a 40 ≤ ∑ i ∈ range 29, c i := by
    have h : (∑ i ∈ range 29, b (11+i)) ≤ ∑ i ∈ range 29, (d.w (11+i+1)*q*B (i+1)) := by
      apply sum_le_sum
      intro i _
      rw [Nat.mul_assoc, Nat.mul_comm q]
      exact Nat.mul_le_mul_left _ (hl i)
    refine (Nat.add_le_add h (Nat.mul_le_mul_left (d.w 40) ht)).trans ?_
    rw [sum_range_succ, sum_range_succ (n:=28) c]
    have ht' : (∑ i ∈ range 28, d.w (11+i+1)*q*B (i+1)) = ∑ i ∈ range 28, c i := by
      apply sum_congr rfl
      intro i hi
      have hh := mem_range.mp hi
      unfold c
      simp only [if_neg (show i ≠ 28 by omega), show 11+i+1=i+12 by omega, Nat.add_zero]
    rw [ht', Nat.add_assoc, Nat.mul_comm (B 29), ← Nat.mul_assoc (d.w 40)]
    exact le_of_eq (congrArg _ (Nat.add_mul _ _ _).symm)
  have eq : (∑ i ∈ range 40, a (i+1)) + a 0 = (∑ i ∈ range 40, a i) + a 40 := by
    rw [← sum_range_succ, sum_range_succ' a (n:=40)]
  have hu : (∑ i ∈ range 40, u i) = (∑ i ∈ range 40, a (i+1)) +
      (∑ i ∈ range 11, b i) + ∑ i ∈ range 29, b (11+i) := by
    simp_rw [ev, sum_add_distrib]
    rw [sum_range_add (n:=11) (m:=29) b, Nat.add_assoc]
  change a 0 ≤ ∑ i ∈ range 11, b i
  omega
attribute [local irreducible] alive
theorem necessary {m : ℕ} (s : Stream m) (hm : m ≤ q) :
    d.w 0 * (alive s 5).card ≤ ∑ i ∈ range 11, d.w (i+1)*(lost s (5+i)).card := by
  apply telescope d (fun i => (alive s (5+i)).card) (fun i => (lost s (5+i)).card)
  · intro i
    exact split_level s (5+i)
  · intro i
    rw [show 5+(11+i)=5+(i+1)+10 by omega]
    exact (late s (5+(i+1)) (by omega)).trans (Nat.mul_le_mul_left _ hm)
  · exact (terminal s).trans (Nat.mul_le_mul_left _ hm)

end Alias29.Header
