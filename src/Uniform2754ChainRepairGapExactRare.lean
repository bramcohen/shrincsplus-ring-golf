import Uniform2754ChainRepairGapExactScale
import Uniform2754ChainRepairGapExactCut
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
open GapEdges
variable {j : ℕ} {I J : Type} [DecidableEq J]
    {S : Finset I} {L : I → Instance n j} {H : Finset J}
    {v : J → Fin n → ℚ} {m : J → ℚ} {link : I → J}

def penalty (a : Shape) := (2:ℚ)^(a.marks.map (Plan.depthPenalty a.h)).sum

theorem Prefix.rare (e : Prefix S L H v m link) {a : Shape} (same : agrees S L a)
    {M : ℕ → ℚ} {C : ℚ} (nc : 0 ≤ C) (nn : ∀ h,0 ≤ M h)
    (roll : ∀ b,RawGroups.rollup H v m b ≤ C*M b)
    (R : ℕ) {p : ℚ} (np : 0 ≤ p)
    (other : ∀ t∈S,(L t).d.residualPrice R ≤
      (L t).d.prior * (∏ i,(L t).d.uplift i) * p) :
    (∑ t∈S,(L t).mult*(L t).d.residualPrice R) ≤
      C * (grades a 0 M 0 * (penalty a * p)) := by
  have P := e.gradeCap same nc nn roll 0 0
  simp only [raised,SheetMass.shifted,Nat.zero_le,if_true,SheetMass.freshCount,
    Nat.descFactorial_zero,Nat.cast_one,pow_zero,mul_one] at P
  rw [←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right P (mul_nonneg (by unfold penalty;positivity) np))
  rw [sum_mul]
  refine sum_le_sum fun t ht => ?_
  have c : (∏ i,(L t).d.uplift i) ≤ penalty a := by
    unfold penalty
    rw [←(same t ht).2.1,←(same t ht).2.2.2]
    exact (L t).d.upliftAll
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((other t ht).trans (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c np)
      (L t).d.priorNN)) (L t).nn
#print axioms Prefix.rare
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

