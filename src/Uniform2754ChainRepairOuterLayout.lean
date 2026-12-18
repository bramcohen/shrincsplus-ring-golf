import Uniform2754ChainRepairOuterHistory
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace RawGroups
variable {I X : Type} [DecidableEq X]

structure Layout (P : Finset Pattern) (S : Finset X) (o : ℚ) where
  seen : Pattern → Finset X
  used : ∀ u∈P,seen u⊆S
  unique : Set.InjOn seen (P : Set Pattern)
  aliasFee : X → ℚ
  newFee : X → ℚ
  nn : ∀ x,0 ≤ aliasFee x ∧ 0 ≤ newFee x
  costs : ∀ u∈P,(1/2:ℚ)^u.bits*o^u.degree  ≤ 
    (∏ x∈seen u,aliasFee x)*(∏ x∈S\seen u,newFee x)

theorem layoutBound {P : Finset Pattern} {s : Finset X} {o : ℚ}
    (l : Layout P s o) : (∑ u∈P,(1/2:ℚ)^u.bits*o^u.degree)  ≤ 
      ∏ x∈s,(l.aliasFee x+l.newFee x) := by
  rw [prod_add]
  have h : P.image l.seen ⊆ s.powerset := by
    intro S g
    obtain ⟨u,m,rfl⟩ := mem_image.mp g
    exact mem_powerset.mpr (l.used u m)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun t _ _ => mul_nonneg
    (prod_nonneg fun i _ => (l.nn i).1) (prod_nonneg fun i _ => (l.nn i).2)))
  rw [sum_image l.unique]
  exact sum_le_sum l.costs

theorem layout (S : Finset (Demand n)) (w : Demand n → ℚ)
    (H : Finset I) (v : I → Fin n → ℚ) (m : I → ℚ)
    (nn : ∀ i∈H,0 ≤ m i) (lo : ∀ i∈H,∀ a,1/2048  ≤  v i a)
    (pay : ∀ xs∈S,w xs  ≤  ∑ i∈H,m i * (∏ a∈owners xs,v i a) * returnPrice xs)
    {s : Finset X} {o A : ℚ} (l : Layout (S.image code) s o) (ho : 0 ≤ o) (ha : 0 ≤ A)
    (roll : ∀ j,rollup H v m j ≤ A*o^j)
    (b : ℕ) :
    sumTerms S w b  ≤  (A * ∏ x∈s,(l.aliasFee x+l.newFee x))*o^b := by
  refine (byPattern S w H v m nn lo pay b).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (layoutBound l) ha) (pow_nonneg ho b))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun u e => ?_
  refine (mul_le_mul_of_nonneg_left (roll (u.degree+b)) (by positivity :
    0 ≤ (1/2:ℚ)^u.bits)).trans (le_of_eq ?_)
  rw [pow_add]
  ring
#print axioms layout
end RawGroups
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

