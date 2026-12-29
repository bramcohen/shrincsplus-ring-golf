import RetainFactored2752
import RetainProductsProof2752
import Mathlib.Tactic.Ring

namespace RetainPacked2752.Products
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem pay_mul (a b : ℕ) : pay a b = a*b := by
  by_cases h : a = 0 <;> simp [pay, h]

theorem sparse_zero (q D y i r : ℕ) (l u : ℕ → Bool) (F G : Panel)
    (hy : D+i < y) : sparse q D y i r l u F G = 0 := by
  simp only [sparse, add_eq]
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro h hh
  have he := mem_range.mp hh
  rw [if_neg (by omega)]

theorem menu_zero (q D y i : ℕ) (F G : Bool → Panel)
    (hy : D+i < y) : menu q D y i F G = 0 := by
  simp only [menu, add_eq, sparse_zero q D y i _ _ _ _ _ hy, sum_const_zero, Nat.add_zero]

theorem sparse_linear (q D y i r : ℕ) (l u : ℕ → Bool) (F : Panel)
    (P : ℕ → ℕ) (G : ℕ → Panel) :
    sparse q D y i r l u F (fun e j => ∑ v ∈ range 16, P v * G v e j) =
      ∑ v ∈ range 16, P v * sparse q D y i r l u F (G v) := by
  simp only [sparse, add_eq, pay_mul, elevate, mul_sum]
  rw [sum_comm (s := range 16)]
  apply sum_congr rfl
  intro a _
  rw [sum_comm (s := range 16)]
  apply sum_congr rfl
  intro h _
  split
  · rename_i hc
    simp only [sum_mul, mul_sum, if_pos hc]
    apply sum_congr rfl
    intro v _
    ring
  · rename_i hc
    simp [hc]

theorem region_linear (q D y i : ℕ) (l u : ℕ → Bool) (F : Panel)
    (P : ℕ → ℕ) (G : ℕ → Panel) :
    (∑ r ∈ range (q+1), sparse q D y i r l u F
      (fun e j => ∑ v ∈ range 16, P v * G v e j)) =
      ∑ v ∈ range 16, P v * ∑ r ∈ range (q+1), sparse q D y i r l u F (G v) := by
  simp only [sparse_linear, mul_sum]
  rw [sum_comm]

theorem menu_linear (q D y i : ℕ) (F : Bool → Panel)
    (P : ℕ → ℕ) (G : ℕ → Bool → Panel) :
    menu q D y i F (fun b e j => ∑ v ∈ range 16, P v * G v b e j) =
      ∑ v ∈ range 16, P v * menu q D y i F (G v) := by
  simp only [menu, add_eq, mul_add, sum_add_distrib]
  rw [region_linear _ _ _ _ _ _ _ P (fun v => G v false),
      region_linear _ _ _ _ _ _ _ P (fun v => G v true),
      region_linear _ _ _ _ _ _ _ P (fun v => G v true)]

theorem groups_linear (q : ℕ) (T : Tables) (d : Fin 4) (m r b s p y D j i x : ℕ) :
    menuGroups q T d m r b s p y D j i x =
      ∑ v ∈ range 16, ranksAt T s p y v j * ticketsAt q T d m r b s p D v i x := by
  have rear :
      (fun big => rearSum T r (limitAt q s p) s p y j big i) =
      (fun big e n => ∑ v ∈ range 16,
        T.rank s p y j v * T.rear r (late (limitAt q s p) v) v big i e n) := by
    funext big e n
    simp only [rearSum, add_eq, pay_mul]
  rw [menuGroups, rear]
  simp only [ranksAt, ticketsAt]
  exact menu_linear q D x i (T.front d m r b) (T.rank s p y j)
    (fun v big => T.rear r (late (limitAt q s p) v) v big i)

end RetainPacked2752.Products
