import Alias29Masks
import Alias29Distinct
namespace Short2755.Primary.RootGame.Alias29.Census
open _root_.Alias29 Windows Distinct Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
def label (n : ℕ) : Fin 3 := if n = 745 then 0 else if n = 820 then 1 else 2
def ind (t : Fin 3) (n : ℕ) : ℕ := if label n = t then 1 else 0
variable (t : Fin 3)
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


def tier (p : S0 X) := label (rawMass p)
def keep := univ.filter (fun p : S0 X => ¬(p ∈ a ∨ p.2 ∈ b ∨ p.2.2 ∈ c ∨ p.2.2.2 ∈ d))
def mark (p : S0 X) := ind t (multiplicity p.2.1 p.2.2.2)
def stage1 (p : S1 X) := ∑ x : X, dropOn a (mark t) (x,p)
def stage2 (p : S2 X) := ∑ x : Fin 992, dropOn b (stage1 t a) (x,p)
def stage3 (p : S3) := ∑ x : X, dropOn c (stage2 t a b) (x,p)
def live := ∑ y : S3, dropOn d (stage3 t a b c) y

private theorem generictotal {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (w : B → D → ℕ) :
    (∑ p : A × B × C × D, w p.2.1 p.2.2.2) =
    Fintype.card A * (Fintype.card C * ∑ y, ∑ x, w x y) := by
  simp only [Fintype.sum_prod_type_right, sum_const, card_univ, smul_eq_mul, ← mul_sum]

theorem live_eq :
    live t a b c d = ∑ p : S0 X,
    if p ∈ a ∨ p.2 ∈ b ∨ p.2.2 ∈ c ∨ p.2.2.2 ∈ d then 0 else (mark t) p := by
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

theorem census (ha : a.card ≤ 614407) (hb : b.card ≤ 82) (hc : c.card ≤ 2) (hd : d.card = 0) :
    npos t ≤ Distinct.count tier (keep a b c d) t + missing t ∧
    Distinct.count tier (keep a b c d) t ≤ npos t := by
  have full : (∑ p : S0 X, mark t p) = npos t := by
    have h := generictotal (A:=X) (C:=X)
      (fun x : Fin 992 => fun y : Fin 412 => ind t (multiplicity x y))
    rw [rectangle_sum, hx] at h
    exact h.trans (by fin_cases t <;> decide +kernel)
  have eq : Distinct.count tier (keep a b c d) t = live t a b c d := by
    rw [live_eq, Distinct.count, Finset.card_eq_sum_ones, sum_filter, keep, sum_filter]
    apply sum_congr rfl
    intro i _
    simp only [mark, ind, tier, rawMass, ite_not] <;> rfl
  rw [eq]
  refine ⟨?_,by
    rw [← full, live_eq]
    exact sum_le_sum fun i _ => by split <;> omega⟩
  have m1 (p : S0 X) : mark t p ≤ 1 := by unfold mark ind; split <;> omega
  have m2 (p : S1 X) : stage1 t a p ≤ 512*ind t (multiplicity p.1 p.2.2) := by
    have u := sum_le_card_nsmul univ (fun i : X => dropOn a (mark t) (i,p))
      (ind t (multiplicity p.1 p.2.2)) (fun _ _ => drop_le _ _ _)
    simpa [stage1,hx] using u
  let n := if t = 2 then N 1 - deep 1 else N 1
  have m3 (p : S2 X) : stage2 t a b p ≤ 512*n := by
    have r : (∑ x : Fin 992, ind t (multiplicity x p.2)) ≤ n := by
      rw [row_sum]
      unfold n
      split <;> fin_cases t <;> decide +kernel
    refine le_trans ?_ (Nat.mul_le_mul_left 512 r)
    rw [mul_sum]
    apply sum_le_sum
    exact fun x _ => (drop_le _ _ _).trans (m2 (x,p))
  have h1 := drop_cost a (mark t) 1 m1
  have h2 := drop_cost b (stage1 t a) 512 (fun p => (m2 p).trans (by unfold ind; split <;> omega))
  have h3 := drop_cost c (stage2 t a b) _ m3
  have h4 := Nat.mul_le_mul_right (512*n) hc
  rw [full, Fintype.sum_prod_type_right] at h1
  rw [Fintype.sum_prod_type_right (dropOn b _)] at h2
  rw [Fintype.sum_prod_type_right (dropOn c _)] at h3
  change _ ≤ (∑ i, stage1 t a i) + _ at h1
  change _ ≤ (∑ i, stage2 t a b i) + _ at h2
  change _ ≤ (∑ i, stage3 t a b c i) + _ at h3
  rw [card_eq_zero.mp hd]
  simp only [live, dropOn, notMem_empty, if_false]
  change _ ≤ _ + (614407 + 512*82 + 512*n*2)
  omega
#print axioms census
end Short2755.Primary.RootGame.Alias29.Census
