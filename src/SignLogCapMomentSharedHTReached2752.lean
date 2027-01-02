import SignLogCapMomentSharedInstalled2752
import SignLogCapMomentSharedHTPrice2752

/-! The actual reached HT estimates from cylinder-local bounds.
See docs/reduction/ReachedSharedHTPrice2752.md. -/

namespace Alias29.U2752.LogCap.Price.FreshCut
open ShrincsGolf OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open Uniform2752.Digest (Mark)
open Uniform2752.SignSheet15 (stageBadQ)
open Finset
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

/-- The HT branches of the two installed shared stage estimates. -/
theorem installed_shared_ht_prices {D : Finset Query} (sk : SecretKey) (m : Message)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (i : ℕ) (j : Level) (c : K D) (s : Fin 3) (n : ℕ) (hn : n < s.val) :
    let top := Top.root Top.scanFull sk
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    let r0 := fun g => kap sk top m tree0 mark0 i g = c ∧
      (onTables sk tree0 mark0 m).live i g = some j ∧
      (onTables sk tree0 mark0 m).kind i g = .shared ∧ stratAt sub sk tree mark i (m, g) = s
    let Next := sharedNext sk m i tree0 mark0 j s
    let run := runC sk top m i r0
    let e0 := e0C sk top m i tree0 mark0 s
    let stop := StopC sk m i tree0 mark0 j Next
    let e := Chain.stageEnd run e0 stop
    let obs := Chain.stageObs run (obsC sk top m i r0) e0 stop
    let pass := fun l g => PassC sk m i tree0 mark0 j Next l (e (l + 1) g) (run g (e (l + 1) g))
    let fail := fun g => FailC sk m i tree0 mark0 j n (e (n + 1) g) (run g (e (n + 1) g))
    let reach := fun g => r0 g ∧ ∀ l, l < n → pass l g
    let cost := fun g => (run g (e (n + 1) g)).1.compressions - (run g (e n g)).1.compressions
    let stage : Fin 4 := ⟨s.val - n, by have := s.isLt; omega⟩
    ∀ z, let E := fun g => obs n g = z ∧ reach g
    (∀ g₀, E g₀ →
      let S := sharedStageCoords sk top m i (e n g₀) g₀
      let C := Cyl S (fun q => g₀ q.val)
      ∃ G : (D → BitVec 256) → Prop,
        ((𝔼 g, if C g ∧ pass n g ∧ G g then blockRate BUDGET_SIGN ^ cost g else 0) ≤
          (htOrdinaryQ stage : ℝ) * (𝔼 g, if C g then (1 : ℝ) else 0)) ∧
        ((𝔼 g, if C g ∧ pass n g ∧ ¬ G g then (1 : ℝ) else 0) ≤
          (stageBadQ stage : ℝ) * (𝔼 g, if C g then (1 : ℝ) else 0)) ∧
        ((𝔼 g, if C g ∧ ¬ pass n g then (1 : ℝ) else 0) ≤
          (htFailureQ stage : ℝ) * (𝔼 g, if C g then (1 : ℝ) else 0))) →
    ((𝔼 g, if E g ∧ pass n g then blockRate BUDGET_SIGN ^ cost g else 0) ≤
      sharedBackA s n * (𝔼 g, if E g then (1 : ℝ) else 0)) ∧
    ((𝔼 g, if E g ∧ fail g then blockRate BUDGET_SIGN ^ cost g else 0) ≤
      sharedBackF s n * (𝔼 g, if E g then (1 : ℝ) else 0)) := by
  intro top tree mark r0 Next run e0 stop e obs pass fail reach cost stage z E bounds
  by_cases witness : ∃ g, E g
  · obtain ⟨g₀, hg₀⟩ := witness
    let S := sharedStageCoords sk top m i (e n g₀) g₀
    let C := Cyl S (fun q => g₀ q.val)
    have sameClass : ∀ g, E g ↔ C g := by
      intro g
      have cyl := shared_stage_cylinder sk top m i tree0 mark0 j s c n
        (g := g₀) (g' := g) hg₀.2.1 hg₀.2.2
      constructor
      · intro hg
        exact cyl.mp ⟨hg.2.1, hg.2.2, hg₀.1.trans hg.1.symm⟩
      · intro hg
        obtain ⟨entry, earlier, same⟩ := cyl.mpr hg
        exact ⟨same.symm.trans hg₀.1, entry, earlier⟩
    obtain ⟨G, ordinary, bad, failure⟩ := bounds g₀ hg₀
    have eventEq : E = C := funext fun g => propext (sameClass g)
    rw [← eventEq] at ordinary bad failure
    have hard (g : D → BitVec 256) (hg : E g) :=
      shared_ht_hard_price (k := s.val - n) (by omega) (by have := s.isLt; omega)
        (shared_ht_block_cap sk top m i r0 tree0 mark0 j s hn hg.2.1.2.1 hg.2.2)
    have priced := shared_ht_stage_split stage E (pass n) G cost ordinary hard bad failure
    have failIsNotPass (g : D → BitVec 256) : fail g ↔ ¬ pass n g :=
      shared_stage_fail_iff_not_pass sk top m i r0 tree0 mark0 j s Next g n
    simpa only [sharedBackA, sharedBackF, if_pos hn, failIsNotPass] using priced
  · have absent (g : D → BitVec 256) : ¬ E g := fun h => witness ⟨g, h⟩
    simp only [absent, false_and, if_false, Finset.expect_const_zero, mul_zero, le_refl, and_self]

#print axioms installed_shared_ht_prices

end
end Alias29.U2752.LogCap.Price.FreshCut
