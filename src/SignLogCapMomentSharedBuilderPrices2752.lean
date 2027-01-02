import SignLogCapMomentSharedBuilderCyl2752
import SignLogCapMomentSharedHTPrice2752

/-! Aggregate the stage estimates over realized common builder transcripts.
See docs/reduction/SharedBuilderPriceAggregation2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Uniform2752.SignSheet15 (stageBadQ)
open Finset
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3500000

/-- Sum uniform conditional bounds for an event over the builder partition. -/
theorem expect_builder_fibers_le {D : Finset Query} {α : Type}
    (m : Message) (prog : OracleComp HashSpec α) (S : Finset D) (v : S → BitVec 256)
    (Q : (D → BitVec 256) → Prop) (localQ : BuilderFiber m prog S v → (D → BitVec 256) → Prop)
    (F : (D → BitVec 256) → ℝ) (price : ℝ) :
    let P := fun (a : BuilderFiber m prog S v) =>
      Cyl (S ∪ builderReadSet m prog a.sample) (fun q => a.sample q.val)
    (∀ a g, P a g → (Q g ↔ localQ a g)) →
    (∀ a, (𝔼 g, if P a g ∧ localQ a g then F g else 0) ≤
      price * (𝔼 g, if P a g then (1 : ℝ) else 0)) →
    (𝔼 g, if Cyl S v g ∧ Q g then F g else 0) ≤ price * (𝔼 g, if Cyl S v g then (1 : ℝ) else 0) := by
  intro P agrees estimate
  letI : Fintype (BuilderFiber m prog S v) := Fintype.ofFinite _
  obtain ⟨partition,unique⟩ := builder_fiber_partition m prog S v
  have event (g : D → BitVec 256) : Cyl S v g ∧ Q g ↔ ∃ a, P a g ∧ localQ a g := by
    constructor
    · rintro ⟨inside,yes⟩
      obtain ⟨a,ha⟩ := (partition g).mp inside
      exact ⟨a,ha,(agrees a g ha).mp yes⟩
    · rintro ⟨a,ha,yes⟩
      exact ⟨(partition g).mpr ⟨a,ha⟩,(agrees a g ha).mpr yes⟩
  rw [expect_of_disjoint_cyl_partition (fun g => Cyl S v g ∧ Q g)
      (fun a g => P a g ∧ localQ a g) event (fun a b g ha hb => unique a b g ha.1 hb.1),
    expect_of_disjoint_cyl_partition (Cyl S v) P partition unique,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => estimate a

/-- Lift the ordinary, defect and failure bounds to the observed cylinder together. -/
theorem shared_ht_prices_from_builder_fibers {D : Finset Query} {α : Type}
    (m : Message) (prog : OracleComp HashSpec α) (S : Finset D) (v : S → BitVec 256)
    (stage : Fin 4) (pass : (D → BitVec 256) → Prop) (cost : (D → BitVec 256) → ℕ) :
    let P := fun (a : BuilderFiber m prog S v) =>
      Cyl (S ∪ builderReadSet m prog a.sample) (fun q => a.sample q.val)
    (∀ a, ∃ good : (D → BitVec 256) → Prop,
      ((𝔼 g, if P a g ∧ pass g ∧ good g then blockRate BUDGET_SIGN ^ cost g else 0) ≤
        (htOrdinaryQ stage : ℝ) * (𝔼 g, if P a g then (1 : ℝ) else 0)) ∧
      ((𝔼 g, if P a g ∧ pass g ∧ ¬ good g then (1 : ℝ) else 0) ≤
        (stageBadQ stage : ℝ) * (𝔼 g, if P a g then (1 : ℝ) else 0)) ∧
      ((𝔼 g, if P a g ∧ ¬ pass g then (1 : ℝ) else 0) ≤
        (htFailureQ stage : ℝ) * (𝔼 g, if P a g then (1 : ℝ) else 0))) →
    ∃ G : (D → BitVec 256) → Prop,
      ((𝔼 g, if Cyl S v g ∧ pass g ∧ G g then blockRate BUDGET_SIGN ^ cost g else 0) ≤
        (htOrdinaryQ stage : ℝ) * (𝔼 g, if Cyl S v g then (1 : ℝ) else 0)) ∧
      ((𝔼 g, if Cyl S v g ∧ pass g ∧ ¬ G g then (1 : ℝ) else 0) ≤
        (stageBadQ stage : ℝ) * (𝔼 g, if Cyl S v g then (1 : ℝ) else 0)) ∧
      ((𝔼 g, if Cyl S v g ∧ ¬ pass g then (1 : ℝ) else 0) ≤
        (htFailureQ stage : ℝ) * (𝔼 g, if Cyl S v g then (1 : ℝ) else 0)) := by
  intro P localBounds
  let good := fun a => Classical.choose (localBounds a)
  have estimates (a : BuilderFiber m prog S v) := Classical.choose_spec (localBounds a)
  obtain ⟨_,unique⟩ := builder_fiber_partition m prog S v
  let G := fun g => ∃ a, P a g ∧ good a g
  have same (a : BuilderFiber m prog S v) (g : D → BitVec 256) (ha : P a g) : G g ↔ good a g := by
    constructor
    · rintro ⟨b,hb,yes⟩
      have eq : b = a := unique _ _ _ hb ha
      subst b
      exact yes
    · intro yes
      exact ⟨a,ha,yes⟩
  refine ⟨G,?_,?_,?_⟩
  · exact expect_builder_fibers_le m prog S v (fun g => pass g ∧ G g)
      (fun a g => pass g ∧ good a g) (fun g => blockRate BUDGET_SIGN ^ cost g) _
      (fun a g ha => and_congr Iff.rfl (same a g ha)) (fun a => (estimates a).1)
  · exact expect_builder_fibers_le m prog S v (fun g => pass g ∧ ¬ G g)
      (fun a g => pass g ∧ ¬ good a g) (fun _ => 1) _
      (fun a g ha => and_congr Iff.rfl (not_congr (same a g ha))) (fun a => (estimates a).2.1)
  · exact expect_builder_fibers_le m prog S v (fun g => ¬ pass g)
      (fun _ g => ¬ pass g) (fun _ => 1) _ (fun _ _ _ => Iff.rfl) (fun a => (estimates a).2.2)

#print axioms expect_builder_fibers_le
#print axioms shared_ht_prices_from_builder_fibers

end
end Alias29.U2752.LogCap.Price
