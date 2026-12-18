import Uniform2754HighSourceOrbitOffers
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {I : Type} [DecidableEq I] {V G : Finset I} {target w limit : ℕ} {credit : I → ℕ}

def trimmed (V : Finset I) (credit : I → ℕ) (target : ℕ) :=
  target ≤ ∑ i∈V,credit i ∧ ∀ i∈V,(∑ j∈V,credit j) < target + credit i

theorem fromPart {t : I → Ticket} {s q z n : ℕ} {d : Fin 4}
    (part : Part s q z d n V t) :
    trimmed V (fun i => (t i).credit (depth s d n)) (goal q z s d n) := by
  rw [goalEq]
  exact ⟨part.1,fun i hi => (part.2 i hi).2.2.2⟩

theorem peel (h : trimmed V credit target) (maxCount : V.card ≤ limit)
    (sub : G ⊆ V) (same : ∀ i∈G,credit i=w) (pos : 0 < w) :
    G.card ≤ min limit ((target+w-1)/w) ∧
    (V \ G).card ≤ limit-G.card ∧
    trimmed (V \ G) credit (target-G.card*w) := by
  have eq : (∑ i∈V \ G,credit i)+G.card*w=∑ i∈V,credit i := by
    have a : ∑ i∈G,credit i=G.card*w := by rw [sum_congr rfl same,sum_const,smul_eq_mul]
    rw [←a,sum_sdiff sub]
  have first := h.1
  have len := card_le_card sub
  refine ⟨le_min (len.trans maxCount) ?_,?_,?_,?_⟩
  · rcases G.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    have z := h.2 i (sub hi)
    rw [same i hi] at z
    rw [Nat.le_div_iff_mul_le pos]
    omega
  · rw [card_sdiff_of_subset sub]
    omega
  · omega
  intro i hi
  have z := h.2 i (mem_sdiff.mp hi).1
  omega
#print axioms peel
#print axioms fromPart
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
