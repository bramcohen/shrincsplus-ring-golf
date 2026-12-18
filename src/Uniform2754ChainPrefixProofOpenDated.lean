import Uniform2754ChainPrefixProofOpenFees
import Uniform2754ChainLateProofDated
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


namespace GapEdges

open Reentry.Ordinary2754


variable {i : ℕ} {p : Tapes (Fin n)} {y g : ℤ} {xs ys : Demand n}
open LateCount.Full
theorem sideDated (e : Split (siblingFrame w i) p (i+1) y g xs ys)
    (s : Finset (Fin n)) (z : (Fin n) → Cover.Mark (Fin n)) (r : (Fin n) → ℕ) (d : (Fin n) → ℤ) (inner : (Fin n))
    (marks : ∀ a ∈ s, z a ∈ (xs++ys) ∧ (z a).key=a)
    (valid : ∀ a ∈ s, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4)
    (site : ∀ a ∈ s, (releaseFrame w i (r a)).atSite 0 (p.pos a (r a)) (d a))
    (unique : ∀ a ∈ s, r a=i+1 → d a=1 → a=inner) :
    (∏ a ∈ s, 2^(11-(i+1-r a+(z a).i))) ≤
      (∏ a ∈ s, dated (i+1) (r a) (d a)) * 2 := by
  let cheap := fun a => baseFee (i+1) (r a) * priorFee (d a) ≤ 2^(11-(i+1-r a))
  have g := feeSplit e (s.filter cheap) z r d inner
    (fun a ha => marks a (mem_filter.mp ha).1) (fun a ha => valid a (mem_filter.mp ha).1)
    (fun a ha => site a (mem_filter.mp ha).1) (fun a ha => unique a (mem_filter.mp ha).1)
  rw [←prod_filter_mul_prod_filter_not s cheap,←prod_filter_mul_prod_filter_not s cheap (fun a => dated (i+1) (r a) (d a)),mul_right_comm _ _ 2]
  apply Nat.mul_le_mul
  · refine g.trans_eq (congrArg (· * _) (prod_congr rfl ?_))
    exact fun a ha => (min_eq_left (show cheap a from (mem_filter.mp ha).2)).symm
  · apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro a ha
    rw [dated,min_eq_right (le_of_not_ge (show ¬cheap a from (mem_filter.mp ha).2))]
    exact Nat.pow_le_pow_right (by decide) (by omega)


#print axioms sideDated
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
