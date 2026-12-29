import Uniform2752InteriorBandLateTree

/-! Cost of joining the two halves. A shared marker is paid
once, so only the recursive pair needs a division by p. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.EndTree
open Finset
set_option autoImplicit false

def bill (p : ℚ) (F : Family) := ∑ A ∈ F, p^A.card

theorem join_le (p : ℚ) (pos : 0 ≤ p) (F G : Family) :
    bill p (join F G) ≤ ∑ A ∈ F, ∑ B ∈ G, p^(A ∪ B).card := by
  rw [bill,join,← sum_product']
  exact sum_image_le_of_nonneg fun _ _ => by positivity

theorem together (p : ℚ) (pos : 0 < p) (small : p ≤ 1) (A B : Term)
    (cap : (A ∩ B).card ≤ 1) :
    p^(A ∪ B).card ≤ p^A.card * p^B.card / p := by
  apply (le_div_iff₀ pos).mpr
  rw [← pow_succ,← pow_add]
  apply pow_le_pow_of_le_one pos.le small
  have := card_union_add_card_inter A B
  omega

theorem apart (p : ℚ) (a : Mark) (A : Term) (ha : a ∉ A) :
    p^(({a} : Term) ∪ A).card = p * p^A.card := by
  rw [singleton_union,card_insert_of_notMem ha,pow_succ,mul_comm]

theorem total (p : ℚ) (pos : 0 < p) (small : p ≤ 1) (F G : Family)
    (a b : Mark) (ne : a ≠ b) (newA : ∀ A ∈ F, a ∉ A ∧ b ∉ A)
    (newB : ∀ B ∈ G, a ∉ B ∧ b ∉ B)
    (cap : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).card ≤ 1) :
    bill p (join (insert {a} F) (insert {b} G)) ≤
      p^2 + p*bill p G + (p*bill p F + bill p F * bill p G / p) := by
  have na : ({a} : Term) ∉ F := fun h => (newA _ h).1 (mem_singleton_self _)
  have nb : ({b} : Term) ∉ G := fun h => (newB _ h).2 (mem_singleton_self _)
  refine (join_le p pos.le _ _).trans ?_
  rw [sum_insert na,sum_insert nb,apart p a _ (by simpa using ne),card_singleton,pow_one,sq]
  apply add_le_add
  · rw [bill,mul_sum]
    exact add_le_add le_rfl (sum_le_sum fun B hb => (apart p a B (newB B hb).1).le)
  rw [bill,bill,mul_sum,sum_mul,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro A ha
  rw [sum_insert nb,union_comm A {b},apart p b A (newA A ha).2,mul_sum,sum_div]
  exact add_le_add le_rfl (sum_le_sum fun B hb => together p pos small A B (cap A ha B hb))

#print axioms total
end Short2755.Primary.RootGame.Alias29.Contacts.EndTree
