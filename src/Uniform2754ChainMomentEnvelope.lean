import Uniform2754HighSourceTail
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace Envelope
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {α : Type} [DecidableEq α]

def coeff : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0,_,0 => 1
  | 0,_,_+1 => 0
  | _+1,_,0 => 1
  | n+1,f,k+1 => coeff n (fun i => f (i+1)) (k+1) +
      (k+1:ℚ)*f 0*coeff n (fun i => f (i+1)) k

theorem sortedBound (s : Finset α) (r : α → ℚ) (nn : ∀ a ∈ s,0 ≤ r a)
    (f : ℕ → ℚ) (cap : ∀ i,(s.filter (fun a => f i < r a)).card ≤ i) (b : ℕ) :
    orderedCost s r b ≤ coeff s.card f b := by
  induction s using Finset.strongInductionOn generalizing f b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s
      cases b with
      | zero => simp [coeff,orderedCost,subsetCost]
      | succ k => simp [coeff,orderedCost]
    obtain ⟨a,ha,mx⟩ := exists_max_image s r ne
    let u := s.erase a
    have sub : u ⊂ s := erase_ssubset ha
    have fresh : a ∉ u := notMem_erase _ _
    have un : insert a u = s := insert_erase ha
    have price : r a ≤ f 0 := by
      by_contra! h
      have pos := card_pos.mpr (show (s.filter fun z => f 0 < r z).Nonempty from
        ⟨a,mem_filter.mpr ⟨ha,h⟩⟩)
      exact (not_lt_of_ge (cap 0)) pos
    have tails (i : ℕ) : (u.filter (fun z => f (i+1) < r z)).card ≤ i := by
      by_cases big : f (i+1) < r a
      · have c := cap (i+1)
        rw [←un,filter_insert,if_pos big,card_insert_of_notMem (fun h => fresh (mem_filter.mp h).1)] at c
        exact Nat.le_of_succ_le_succ c
      · have e : u.filter (fun z => f (i+1) < r z) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          obtain ⟨m,h⟩ := mem_filter.mp hz
          exact big (h.trans_le (mx z (sub.1 m)))
        simp [e]
    have recB := ih u sub (fun z hz => nn z (sub.1 hz)) (fun i => f (i+1)) tails
    have sz : s.card = u.card+1 := by rw [←un,card_insert_of_notMem fresh]
    cases b with
    | zero => simp [orderedCost,subsetCost,sz,coeff]
    | succ k =>
      have nonneg : 0 ≤ orderedCost u r k := by
        unfold orderedCost subsetCost
        exact mul_nonneg (by positivity) (sum_nonneg fun t ht =>
          prod_nonneg fun z hz => nn z (sub.1 ((mem_powersetCard.mp ht).1 hz)))
      rw [sz,coeff,←un,markerUpdate u r fresh]
      exact add_le_add (recB _) (mul_le_mul (mul_le_mul_of_nonneg_left price (by positivity))
        (recB _) nonneg (mul_nonneg (by positivity) ((nn a ha).trans price)))

def rates (high mid recent i : ℕ) : ℚ :=
  if i < high then 8 else if i < high+mid then 4 else if i < recent then 2 else 1

theorem major (s : Finset α) (r : α → ℚ) {high mid recent : ℕ}
    (nn : ∀ a ∈ s,0 ≤ r a) (top : ∀ a ∈ s,r a ≤ 8)
    (four : (s.filter fun a => 4 < r a).card ≤ high)
    (two : (s.filter fun a => 2 < r a).card ≤ high+mid)
    (one : (s.filter fun a => 1 < r a).card ≤ recent) (b : ℕ) :
    orderedCost s r b ≤ coeff s.card (rates high mid recent) b := by
  refine sortedBound s r nn _ ?_ b
  intro i
  unfold rates
  split_ifs
  · have e : s.filter (fun a => 8 < r a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact (not_lt_of_ge (top a (mem_filter.mp ha).1)) (mem_filter.mp ha).2
    simp [e]
  · exact four.trans (by omega)
  · exact two.trans (by omega)
  · exact one.trans (by omega)
#print axioms major
end
end Envelope
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
