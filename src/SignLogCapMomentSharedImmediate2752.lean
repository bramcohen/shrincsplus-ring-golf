import SignLogCapMomentSharedInstalled2752

/-! An already determined immediate failure has unit conditional weight.
See docs/reduction/SharedImmediateFailureObstruction2752.md. -/

namespace Alias29.U2752.LogCap.Price.FreshCut
open ShrincsGolf OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open Uniform2752.Digest (Mark)
open Finset
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

private theorem mass_pos_of_member {X : Type} [Fintype X] {E : X → Prop} {x : X} (mem : E x) :
    0 < 𝔼 y : X, if E y then (1 : ℝ) else 0 := by
  letI : Nonempty X := ⟨x⟩
  rw [Finset.expect_eq_sum_div_card]
  refine div_pos ?_ (Nat.cast_pos.mpr Fintype.card_pos)
  have one : (1 : ℝ) ≤ ∑ y : X, if E y then (1 : ℝ) else 0 := by
    have le := single_le_sum (f := fun y : X => if E y then (1 : ℝ) else 0)
      (fun y _ => by split <;> norm_num) (mem_univ x)
    simpa only [if_pos mem] using le
  exact zero_lt_one.trans_le one

theorem installed_failure_bound_excludes_immediate {D : Finset Query}
    (sk : SecretKey) (m : Message)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (i : ℕ) (j : Level) (c : K D) (s : Fin 3) (n : ℕ) (hn : n < s.val + 1)
    (bounds : InstalledSharedStages sk m tree0 mark0 i j c s)
    (small : sharedBackF s n < 1) :
    let top := Top.root Top.scanFull sk
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    let trace := onTables sk tree0 mark0 m
    let r0 := fun g => kap sk top m tree0 mark0 i g = c ∧
      trace.live i g = some j ∧ trace.kind i g = .shared ∧ stratAt sub sk tree mark i (m,g) = s
    let Next := sharedNext sk m i tree0 mark0 j s
    let run := runC sk top m i r0
    let e0 := e0C sk top m i tree0 mark0 s
    let stop := StopC sk m i tree0 mark0 j Next
    let e := Chain.stageEnd run e0 stop
    let pass := fun k g => PassC sk m i tree0 mark0 j Next k (e (k+1) g) (run g (e (k+1) g))
    let reach := fun g => r0 g ∧ ∀ k, k < n → pass k g
    ∀ g, reach g → ¬ FailC sk m i tree0 mark0 j n (e n g) (run g (e n g)) := by
  intro top tree mark trace r0 Next run e0 stop e pass reach g reached now
  let observe := Chain.stageObs run (obsC sk top m i r0) e0 stop
  let E := fun v => observe n v = observe n g ∧ reach v
  let failure := fun v => FailC sk m i tree0 mark0 j n (e (n+1) v) (run v (e (n+1) v))
  let factor := fun v => blockRate BUDGET_SIGN ^
    ((run v (e (n+1) v)).1.compressions - (run v (e n v)).1.compressions)
  have bound :
      (𝔼 v, if E v ∧ failure v then factor v else 0) ≤
        sharedBackF s n * (𝔼 v, if E v then (1 : ℝ) else 0) :=
    bounds.2.2 n hn (observe n g)
  have stalled (v : D → BitVec 256) (event : E v) : failure v ∧ factor v = 1 := by
    have same := Chain.stageObs_atEnd (hdetC sk top m i r0) event.1
      (FailC sk m i tree0 mark0 j n) (k := n) le_rfl
    have atEntry : FailC sk m i tree0 mark0 j n (e n v) (run v (e n v)) := by
      change _ = FailC sk m i tree0 mark0 j n (e n g) (run g (e n g)) at same
      rw [same]
      exact now
    have hit : stop n (e n v) (run v (e n v)) := by
      rcases atEntry with closed | cut
      · exact .inl closed
      · exact .inr (.inr cut)
    have ends : e (n+1) v = e n v := by
      refine le_antisymm ?_ (Chain.stageEnd_mono run e0 stop v (Nat.le_succ n))
      by_contra forever
      exact (Chain.firstAfter_min (run := run) (P := stop n) le_rfl (Nat.lt_of_not_ge forever)) hit
    refine ⟨?_,?_⟩
    · unfold failure
      rw [ends]
      exact atEntry
    · unfold factor
      rw [ends,Nat.sub_self,pow_zero]
  have equality : (𝔼 v, if E v ∧ failure v then factor v else 0) =
      𝔼 v, if E v then (1 : ℝ) else 0 := by
    refine expect_congr rfl fun v _ => ?_
    by_cases here : E v
    · obtain ⟨fail,weight⟩ := stalled v here
      simp only [here,fail,weight,true_and,if_true]
    · simp only [here,false_and,if_false]
  rw [equality] at bound
  have pos := mass_pos_of_member (E := E) (x := g) ⟨rfl,reached⟩
  have strict := mul_lt_mul_of_pos_right small pos
  rw [one_mul] at strict
  exact (not_lt_of_ge bound) strict

#print axioms installed_failure_bound_excludes_immediate

end
end Alias29.U2752.LogCap.Price.FreshCut
