import Uniform2754ChainRepairGapExactCut
import Uniform2754ChainRepairGapRaisedBounds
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


namespace Grouped
open Forest
variable {j : ℕ} {I J : Type} [DecidableEq J]
    {S : Finset I} {L : I → Instance n j} {H : Finset J}
    {v : J → Fin n → ℚ} {m : J → ℚ} {link : I → J}

def smallSets (a : Shape) (R : ℕ) :=
  (slotsHere a.g a.h).powerset.filter (Forest.minimal a.g a.h R)

theorem valueSmall {a : Shape} (same : agrees S L a) (R : ℕ) {l : ℕ}
    (lo : 29 ≤ n) (hi : n ≤ 73)
    (fresh : ∀ t∈S,∀ b, l ≤ b → loose b (L t).d.Q ∧ ∀ i,loose b ((L t).d.A i))
    (V : Finset Spot → ℚ) (site : ∀ s∈smallSets a R,Plan.localPrice n j l s (V s)) :
    value S L 1 ≤
      (∑ s∈smallSets a R,(∑ t∈S,(L t).mult*(L t).d.mass s) * V s) +
      ∑ t∈S,(L t).mult*(L t).d.residualPrice R := by
  simp only [sum_mul]
  rw [sum_comm,←sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have eq : (L t).d.ordinarySets R=smallSets a R := by
    rw [Plan.ordinarySets,(same t ht).1,(same t ht).2.1]
    rfl
  have goal := (L t).d.smallPriced R V fun s hs =>
    (L t).d.localPriceBound lo hi (mem_powerset.mp (mem_filter.mp hs).1)
      (site s (eq ▸ hs)) (fresh t ht)
  rw [eq] at goal
  rw [Plan.weight,one_pow,one_mul]
  refine (mul_le_mul_of_nonneg_left goal (L t).nn).trans (le_of_eq ?_)
  rw [mul_add,mul_sum]
  simp only [mul_assoc]
#print axioms valueSmall
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

