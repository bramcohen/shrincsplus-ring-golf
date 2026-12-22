import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Uniform2754.OrderedStart.Pivot
open Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {I Z : Type} [DecidableEq I] {S : Finset I} {p : ℚ} {x : I → ℚ}

/-- For a prescribed set of relative positions, sum the mass of one
owner over the target site instead of charging its pointwise cap. -/
theorem omitPivot (s : Finset Z) (a : I) (ha : a ∈ S) (hp : 0 ≤ p)
    (hx : ∀ i ∈ S, 0 ≤ x i) (t : Z → ℚ) (w : I → Z → ℚ)
    (tc : ∀ z ∈ s, t z ≤ p)
    (wn : ∀ i ∈ S, ∀ z ∈ s, 0 ≤ w i z)
    (wc : ∀ i ∈ S, ∀ z ∈ s, w i z ≤ p * (1 + x i))
    (mass : ∑ z ∈ s, w a z ≤ 1) :
    ∑ z ∈ s, t z * ∏ i ∈ S, w i z ≤
      p^S.card * ∏ i ∈ S.erase a, (1 + x i) := by
  have nonneg : 0 ≤ p^S.card * ∏ i ∈ S.erase a, (1 + x i) :=
    mul_nonneg (pow_nonneg hp _) (prod_nonneg fun i hi =>
      add_nonneg zero_le_one (hx i (mem_of_mem_erase hi)))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right mass nonneg).trans_eq (one_mul _))
  rw [sum_mul]
  apply sum_le_sum
  intro z hz
  rw [←mul_prod_erase S (fun i => w i z) ha]
  have h := prod_le_prod (s:=S.erase a)
    (fun i hi => wn i (mem_of_mem_erase hi) z hz)
    (fun i hi => wc i (mem_of_mem_erase hi) z hz)
  refine (mul_le_mul (tc z hz)
    (mul_le_mul_of_nonneg_left h (wn a ha z hz))
    (mul_nonneg (wn a ha z hz) (prod_nonneg fun i hi =>
      wn i (mem_of_mem_erase hi) z hz)) hp).trans_eq ?_
  rw [prod_mul_distrib,prod_const,←card_erase_add_one ha,pow_succ]
  ring

def extra (x : I → ℚ) (R : Finset I) :=
  if h : R.Nonempty then (∏ i ∈ R, x i) / R.sup' h x else 0

def subsets (S : Finset I) := S.powerset.filter fun R => 2 ≤ R.card

def factor (x : I → ℚ) (S : Finset I) := 1 + ∑ R ∈ subsets S, extra x R

omit [DecidableEq I] in
theorem extraNN (hx : ∀ i ∈ S, 0 ≤ x i) {R : Finset I} (sub : R ⊆ S) :
    0 ≤ extra x R := by
  rw [extra]
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    exact div_nonneg (prod_nonneg fun j hj => hx j (sub hj))
      ((hx i (sub hi)).trans (le_sup' x hi))
  exact le_rfl

theorem expansion (a : I) (ha : a ∈ S) (hx : ∀ i ∈ S, 0 ≤ x i)
    (top : ∀ i ∈ S, x i ≤ x a) :
    ∏ i ∈ S.erase a, (1 + x i) ≤ factor x S := by
  have nn : ∀ R ∈ subsets S, 0 ≤ extra x R :=
    fun _ h => extraNN hx (mem_powerset.mp (mem_filter.mp h).1)
  by_cases zero : x a = 0
  · have h : (∏ i ∈ S.erase a, (1 + x i)) = 1 := by
      apply prod_eq_one
      intro i hi
      have h := mem_of_mem_erase hi
      rw [le_antisymm ((top i h).trans_eq zero) (hx i h),add_zero]
    rw [h,factor]
    exact le_add_of_nonneg_right (sum_nonneg nn)
  let P := (S.erase a).powerset
  have base : ∅ ∈ P := mem_powerset.mpr (empty_subset _)
  rw [prod_one_add,←add_sum_erase P _ base,prod_empty,factor]
  apply add_le_add_right
  let f : Finset I → Finset I := fun T => insert a T
  have sub (T : Finset I) (h : T ∈ P.erase ∅) : T ⊆ S.erase a :=
    mem_powerset.mp (mem_of_mem_erase h)
  have out (T : Finset I) (h : T ∈ P.erase ∅) : a ∉ T :=
    fun ha => (mem_erase.mp (sub T h ha)).1 rfl
  have inj : Set.InjOn f ↑(P.erase ∅) := by
    intro T h U u eq
    have same := congrArg (fun s : Finset I => s.erase a) eq
    simpa only [f,erase_insert (out T h),erase_insert (out U u)] using same
  have incl : (P.erase ∅).image f ⊆ subsets S := by
    intro R h
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset ha ((sub T hT).trans (erase_subset _ _))),?_⟩
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hT).1)
    rw [show f T = insert a T by rfl,card_insert_of_notMem (out T hT)]
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl (fun R h _ => nn R h))
  rw [sum_image inj]
  apply sum_le_sum
  intro T hT
  have hi : f T ⊆ S := mem_powerset.mp (mem_filter.mp (incl (mem_image_of_mem f hT))).1
  have piv : a ∈ f T := mem_insert_self _ _
  have ne : (f T).Nonempty := ⟨a,piv⟩
  have eq : (f T).sup' ne x = x a :=
    le_antisymm (sup'_le _ _ fun i h => top i (hi h)) (le_sup' x piv)
  rw [extra,dif_pos ne,eq,show f T = insert a T by rfl,
    prod_insert (out T hT),mul_div_cancel_left₀ _ zero]

theorem relative (s : Finset Z) (hp : 0 ≤ p) (hx : ∀ i ∈ S, 0 ≤ x i)
    (t : Z → ℚ) (w : I → Z → ℚ)
    (tc : ∀ z ∈ s, t z ≤ p) (tm : ∑ z ∈ s, t z ≤ 1)
    (wn : ∀ i ∈ S, ∀ z ∈ s, 0 ≤ w i z)
    (wc : ∀ i ∈ S, ∀ z ∈ s, w i z ≤ p * (1 + x i))
    (wm : ∀ i ∈ S, ∑ z ∈ s, w i z ≤ 1) :
    ∑ z ∈ s, t z * ∏ i ∈ S, w i z ≤ p^S.card * factor x S := by
  rcases S.eq_empty_or_nonempty with e|ne
  · subst S
    have e : subsets (∅ : Finset I) = ∅ := by ext; simp [subsets]; grind
    simpa [factor,e] using tm
  obtain ⟨a,ha,top⟩ := exists_max_image S x ne
  exact (omitPivot s a ha hp hx t w tc wn wc (wm a ha)).trans
    (mul_le_mul_of_nonneg_left (expansion a ha hx top) (pow_nonneg hp _))

#print axioms relative
end
end Uniform2754.OrderedStart.Pivot
