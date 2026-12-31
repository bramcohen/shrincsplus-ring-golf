import Alias29Map
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
open Finset
namespace Alias29

abbrev S3 := Fin 412
abbrev S2 (X : Type) := X × S3
abbrev S1 (X : Type) := Fin 992 × S2 X
abbrev S0 (X : Type) := X × S1 X

def dropOn {α : Type} [DecidableEq α] (bad : Finset α) (f : α → ℕ) (i : α) :=
  if i ∈ bad then 0 else f i

private theorem drop_le {α : Type} [DecidableEq α] (bad : Finset α) (f : α → ℕ) (i : α) :
    dropOn bad f i ≤ f i := by
  unfold dropOn
  split <;> omega

private theorem drop_cost {α : Type} [Fintype α] [DecidableEq α]
    (bad : Finset α) (f : α → ℕ) (n : ℕ) (h : ∀ i, f i ≤ n) :
    (∑ i, f i) ≤ (∑ i, dropOn bad f i) + bad.card*n := by
  have u := sum_le_card_nsmul bad f n (fun i _ => h i)
  rw [smul_eq_mul] at u
  refine le_trans ?_ (Nat.add_le_add_left u _)
  have e := sum_ite_mem univ bad f
  rw [univ_inter] at e
  rw [← e, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold dropOn
  split <;> omega

variable {X : Type} [Fintype X] [DecidableEq X]
variable (a : Finset (S0 X)) (b : Finset (S1 X)) (c : Finset (S2 X)) (d : Finset S3)

def rawMass (p : S0 X) := multiplicity p.2.1 p.2.2.2

def stage1 (p : S1 X) := ∑ x : X, dropOn a rawMass (x,p)
def stage2 (p : S2 X) := ∑ x : Fin 992, dropOn b (stage1 a) (x,p)
def stage3 (p : S3) := ∑ x : X, dropOn c (stage2 a b) (x,p)
def live := ∑ y : S3, dropOn d (stage3 a b c) y

private theorem generictotal {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (w : B → D → ℕ) :
    (∑ p : A × B × C × D, w p.2.1 p.2.2.2) =
    Fintype.card A * (Fintype.card C * ∑ y, ∑ x, w x y) := by
  simp only [Fintype.sum_prod_type_right, sum_const, card_univ, smul_eq_mul, ← mul_sum]

omit [DecidableEq X] in theorem raw_total : (∑ p : S0 X, rawMass p) = Fintype.card X * (Fintype.card X * (29*4992*2160)) := by
  have h := generictotal (A:=X) (C:=X)
    (fun x : Fin 992 => fun y : Fin 412 => multiplicity x y)
  exact h.trans (congrArg (fun n => Fintype.card X * (Fintype.card X * n)) total_count)
  
theorem live_eq :
    live a b c d = ∑ p : S0 X,
    if p ∈ a ∨ p.2 ∈ b ∨ p.2.2 ∈ c ∨ p.2.2.2 ∈ d then 0 else rawMass p := by
  simp only [live, stage3, stage2, stage1, dropOn, Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro y _
  by_cases hy : y ∈ d
  · simp [hy]
  simp only [if_neg hy]
  apply sum_congr rfl
  intro z _
  by_cases hz : (z,y) ∈ c
  · simp [hz]
  simp only [if_neg hz]
  apply sum_congr rfl
  intro x _
  by_cases hx : (x,z,y) ∈ b <;> simp [hx,hz,hy]

variable (hx : Fintype.card X = 512)
include hx
private theorem bound1 (p : S1 X) : stage1 a p ≤ 512*multiplicity p.1 p.2.2 := by
  have u := sum_le_card_nsmul univ (fun i : X => dropOn a rawMass (i,p))
    (multiplicity p.1 p.2.2) (fun _ _ => drop_le _ _ _)
  simpa [stage1,hx] using u

private theorem bound2 (p : S2 X) : stage2 a b p ≤ 512*(29*4992*6) := by
  refine le_trans ?_ (Nat.mul_le_mul_left 512 (row_bound p.2))
  rw [mul_sum]
  apply sum_le_sum
  exact fun x _ => (drop_le _ _ _).trans (bound1 a hx (x,p))

private theorem bound3 (p : S3) : stage3 a b c p ≤ 512*(512*(29*4992*6)) := by
  have u := sum_le_card_nsmul univ (fun i : X => dropOn c (stage2 a b) (i,p))
    (512*(29*4992*6)) (fun i _ => (drop_le _ _ _).trans (bound2 a b hx (i,p)))
  simpa [stage3,hx] using u

theorem loss :
    29*2826625351680 ≤ live a b c d +
      (a.card + 512*b.card)*(29*36) + (c.card + 512*d.card)*(512*(29*4992*6)) := by
  have ha := drop_cost a rawMass (29*36) (fun p => single_bound p.2.1 p.2.2.2)
  have hb := drop_cost b (stage1 a) (512*(29*36)) (fun p =>
    (bound1 a hx p).trans (Nat.mul_le_mul_left 512 (single_bound p.1 p.2.2)))
  have hc := drop_cost c (stage2 a b) _ (bound2 a b hx)
  have hd := drop_cost d (stage3 a b c) _ (bound3 a b c hx)
  rw [raw_total, hx, Fintype.sum_prod_type_right] at ha
  rw [Fintype.sum_prod_type_right (dropOn b _)] at hb
  rw [Fintype.sum_prod_type_right (dropOn c _)] at hc
  change _ ≤ (∑ i, stage1 a i) + _ at ha
  change _ ≤ (∑ i, stage2 a b i) + _ at hb
  change _ ≤ (∑ i, stage3 a b c i) + _ at hc
  unfold live
  omega

theorem strong (ha : a.card ≤ 614407) (hb : b.card ≤ 82) (hc : c.card ≤ 2) (hd : d.card = 0) :
    29*2826571050756 ≤ live a b c d := by
  have := loss a b c d hx
  omega

theorem usable (ha : a.card ≤ 614407) (hb : b.card ≤ 145) (hc : c.card ≤ 12) (hd : d.card ≤ 5) :
    29*2787157849860 ≤ live a b c d := by
  have := loss a b c d hx
  omega
end Alias29

-- rss41003
