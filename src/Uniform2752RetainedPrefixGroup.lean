import Uniform2752RetainedPrefix

/-! Collect the tapes, names, guards and block orders before
expanding the two independent choices of labels at fixed lists. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {V L G Y X : Type} [Fintype V] [Fintype L] [Fintype G] [Fintype Y]

def outer (names : V → L → Finset Y) (guard : V → G → Prop) (live : V → L → Prop) :=
  univ.filter fun r : V × L × G × Y =>
    r.2.2.2 ∈ names r.1 r.2.1 ∧ guard r.1 r.2.2.1 ∧ live r.1 r.2.1

theorem gather (names : V → L → Finset Y) (guard : V → G → Prop) (live : V → L → Prop)
    (D : Finset X) (a : V → X → ℚ) (b : V → L → X → ℚ) (β : ℚ) :
    (∑ v, ∑ l, ∑ _ ∈ names v l,
      ((∑ g, if guard v g then ∑ x ∈ D, a v x * b v l x else 0) /
        (Fintype.card V : ℚ)) * (if live v l then β else 0)) =
    ∑ x ∈ D, β * ((∑ r ∈ outer names guard live, a r.1 x * b r.1 r.2.1 x) /
      (Fintype.card V : ℚ)) := by
  conv_rhs => rw [← mul_sum,← sum_div,sum_comm]
  unfold outer
  conv_rhs => rw [sum_filter,Fintype.sum_prod_type,sum_div,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type,sum_div,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type,sum_comm]
  have eq (g : G) (y : Y) :
      (if y ∈ names v l ∧ guard v g ∧ live v l then ∑ x ∈ D, a v x * b v l x else 0) =
        if y ∈ names v l then
          if live v l then if guard v g then ∑ x ∈ D, a v x * b v l x else 0 else 0
        else 0 := by
    split_ifs <;> tauto
  simp only [eq]
  conv_rhs => rw [sum_div,mul_sum]
  refine Eq.trans ?_ (sum_subset (subset_univ (names v l)) ?_)
  · refine sum_congr rfl fun y hy => ?_
    by_cases h : live v l
    · simp only [if_pos hy,if_pos h]
      exact mul_comm _ _
    simp [h,hy]
  intro y _ hy
  simp [hy]

variable {R P A : Type} {F : P → Type} {E : A → Type}

def pairs (U : Finset R)
    (f : (p : P) → Finset (F p)) (e : (a : A) → Finset (E a))
    (pf : (p : P) → R → F p → Prop) (pe : (a : A) → R → E a → Prop)
    (p : P) (a : A) :=
  (U ×ˢ (f p ×ˢ e a)).filter fun z => pf p z.1 z.2.1 ∧ pe a z.1 z.2.2

theorem pair_count (U : Finset R) (J : Finset P) (K : Finset A)
    (f : (p : P) → Finset (F p)) (e : (a : A) → Finset (E a))
    (pf : (p : P) → R → F p → Prop) (pe : (a : A) → R → E a → Prop)
    (wp : P → ℚ) (wa : A → ℚ) :
    (∑ r ∈ U,
      (∑ p ∈ J, wp p * ∑ i ∈ f p, if pf p r i then (1:ℚ) else 0) *
      (∑ a ∈ K, wa a * ∑ j ∈ e a, if pe a r j then (1:ℚ) else 0)) =
    ∑ p ∈ J, ∑ a ∈ K, wp p * wa a * ((pairs U f e pf pe p a).card : ℚ) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have eq : ((pairs U f e pf pe p a).card : ℚ) =
      ∑ r ∈ U, ∑ i ∈ f p, ∑ j ∈ e a, if pf p r i ∧ pe a r j then (1:ℚ) else 0 := by
    unfold pairs
    rw [← sum_boole,Finset.sum_product]
    simp only [Finset.sum_product]
  rw [eq,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  conv_lhs =>
    simp only [sum_mul]
    rw [sum_comm]
  conv_rhs => rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : pf p r i <;> by_cases g : pe a r j <;> simp [h,g]

#print axioms gather
#print axioms pair_count
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
