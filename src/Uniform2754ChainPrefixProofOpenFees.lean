import Uniform2754ChainPrefixProofOpenPrice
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
def sideFees (w : Path) (p : Tapes (Fin n)) (i : ℕ) (xs : List (Cover.Mark (Fin n))) :=
  ∀ (s : Finset (Fin n)) (z : (Fin n) → Cover.Mark (Fin n)) (r : (Fin n) → ℕ) (d : (Fin n) → ℤ) (inner : (Fin n)),
    (∀ a ∈ s, z a ∈ xs ∧ (z a).key=a) →
    (∀ a ∈ s, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4) →
    (∀ a ∈ s, (releaseFrame w i (r a)).atSite 0 (p.pos a (r a)) (d a)) →
    (∀ a ∈ s, r a=i+1 → d a=1 → a=inner) →
    (∏ a ∈ s, 2^(11-(i+1-r a+(z a).i))) ≤
      (∏ a ∈ s, baseFee (i+1) (r a) * priorFee (d a)) * 2


theorem feeSplit (e : Split (siblingFrame w i) p (i+1) y g xs ys) :
    sideFees w p i (xs++ys) := by
  intro s z r d inner marks valid site unique
  have all (a : Fin n) (ha : a ∈ s) : 2^(11-(i+1-r a+(z a).i)) ≤
      (baseFee (i+1) (r a) * priorFee (d a)) * (if a=inner then 2 else 1) := by
    obtain ⟨mem,key⟩ := marks a ha
    obtain ⟨pos,time,lo,hi⟩ := valid a ha
    have start : (releaseFrame w i (r a)).atSite 0 (p.pos (z a).key (r a)) (d a) := by
      rw [key]
      exact site a ha
    have mark : (siblingFrame w i).marker p (i+1) (z a).i (z a).x (z a).key := by
      rcases List.mem_append.mp mem with h|h
      · exact (Band.sided e.before _ h).1.2
      exact (Band.sided e.after _ h).1.2
    obtain ⟨h,b,last,t⟩ := physicalRelease time start mark
    rcases (ageFees lo hi pos time b last t).1 with good | ⟨u,v,_,q,base⟩
    · exact good.trans (Nat.le_mul_of_pos_right _ (by split <;> decide))
    rw [if_pos (unique a ha u v),q,base,v]
    decide
  have bound := prod_le_prod (fun _ _ => Nat.zero_le _) all
  rw [prod_mul_distrib,prod_ite_eq'] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (by split <;> decide))

#print axioms feeSplit
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
