import SignLogTarget2752

/-! Match evaluation on reached segments, keeping startup separate in
the ordered calls. See docs/reduction/SignLogTarget2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.SignRows (AddressStages Stages TreeResult)
open Uniform2752.Asked (calls calls_bind calls_pure restrict_trace)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {sk : SecretKey} {m : Message} {h : Hash} {v : MachineState}
  {α L : Type} {r : Salt} {a : BitVec 256} {p : Place}

structure Started (sk : SecretKey) (m : Message) (h : Hash) (v : MachineState) : Prop where
  commonCalls : ∀ q ∈ calls h (startup sk m), common q
  state : evalWithAnswerFn h (startup sk m) = v

theorem Started.launch_eq (start : Started sk m h v) :
    evalWithAnswerFn h (launch sk m) = v ∧ calls h (launch sk m) = calls h (startup sk m) := by
  obtain ⟨e,c⟩ := restrict_trace common h _ start.commonCalls
  exact ⟨e.trans start.state,c⟩

def Clean (h : Hash) (u : Addr) (x : OracleComp HashSpec α) : Prop :=
  ∀ q ∈ calls h x, permitted u q

theorem Started.segment_eq (start : Started sk m h v) (u : Addr)
    (f : MachineState → OracleComp HashSpec α) (ok : Clean h u (f v)) :
    evalWithAnswerFn h (segment sk m u f) = evalWithAnswerFn h (f v) ∧
    calls h (segment sk m u f) = calls h (startup sk m) ++ calls h (f v) := by
  obtain ⟨e,c⟩ := start.launch_eq
  obtain ⟨value,trace⟩ := restrict_trace (permitted u) h (f v) ok
  unfold segment
  rw [evalWithAnswerFn_bind, calls_bind, e, c, value, trace]
  exact ⟨rfl,rfl⟩

theorem record_calls (x : OracleComp HashSpec α) (g : Hash) :
    calls h (Uniform2752.SignRows.Record.run x g) = calls h x := by
  induction x using OracleComp.inductionOn generalizing g with
  | pure _ => rfl
  | query_bind q k ih =>
    exact congrArg (List.cons q) (ih (h q) (Function.update g q (h q)))

theorem leaf_calls (x : OracleComp HashSpec (TreeResult L ℕ)) (i : L) :
    calls h (AddressStages.selectLeaf x i) = calls h x := by
  unfold AddressStages.selectLeaf
  rw [calls_bind, calls_pure, List.append_nil]

theorem Started.leaf_eq (start : Started sk m h v) (u : Addr)
    (f : MachineState → OracleComp HashSpec (TreeResult L ℕ)) (i : L)
    (ok : Clean h u (AddressStages.selectLeaf (f v) i)) :
    evalWithAnswerFn h (AddressStages.selectLeaf (segment sk m u f) i) =
      evalWithAnswerFn h (AddressStages.selectLeaf (f v) i) := by
  unfold Clean at ok
  rw [leaf_calls] at ok
  rw [AddressStages.select_eval, AddressStages.select_eval, (start.segment_eq u f ok).1]

structure Reached (h : Hash) (T : Stages ℕ Unit) (p : Place) : Prop where
  top : Clean h (.top p.2.2.2) (T.s3 p)
  middle : (T.r3 h p).2.1 = true → Clean h (.suffix p.2.2) (T.s2 p (T.r3 h p).2.2)
  bottom : (T.r3 h p).2.1 = true → (T.r2 h p).2.1 = true →
    Clean h (.branch p.2) (T.s1 p (T.r2 h p).2.2)
  owner : (T.r3 h p).2.1 = true → (T.r2 h p).2.1 = true → (T.r1 h p).2.1 = true →
    Clean h (.leaf p) (T.s0 p (T.r1 h p).2.2)

theorem Started.result (start : Started sk m h v)
    (ok : Reached h ((program v).S r a) p) :
    (S sk m r a).outcome h p = ((program v).S r a).outcome h p := by
  let T := (program v).S r a
  let U := S sk m r a
  have e3 : U.r3 h p = T.r3 h p :=
    start.leaf_eq (.top p.2.2.2) (fun z => (program z).ht2 p.2.2.2) p.2.2.1 ok.top
  change U.outcome h p = T.outcome h p
  unfold Stages.outcome
  rw [e3]
  by_cases b3 : (T.r3 h p).2.1 = true
  · simp only [if_pos b3]
    have e2 : U.r2 h p = T.r2 h p := by
      rw [Stages.r2, e3]
      exact start.leaf_eq (.suffix p.2.2) (fun z => (program z).ht1 p.2.2 (T.r3 h p).2.2) p.2.1 (ok.middle b3)
    rw [e2]
    by_cases b2 : (T.r2 h p).2.1 = true
    · simp only [if_pos b2]
      have e1 : U.r1 h p = T.r1 h p := by
        rw [Stages.r1, e2]
        exact start.leaf_eq (.branch p.2) (fun z => (program z).ht0 p.2 (T.r2 h p).2.2) p.1 (ok.bottom b3 b2)
      rw [e1]
      by_cases b1 : (T.r1 h p).2.1 = true
      · simp only [if_pos b1]
        have e0 : U.r0 h p = T.r0 h p := by
          rw [Stages.r0, e1]
          exact (start.segment_eq (.leaf p) (fun z => (program z).owner r a p (T.r1 h p).2.2)
            (ok.owner b3 b2 b1)).1
        rw [e0]
      · simp only [if_neg b1]
    · simp only [if_neg b2]
  · simp only [if_neg b3]

theorem Started.visit_eq (start : Started sk m h v)
    (ok : Reached h ((program v).S r a) p) :
    evalWithAnswerFn h (visit sk m r a p) =
      evalWithAnswerFn h ((program v).visit r a p) := by
  rw [compose, AddressStages.visit, Stages.compose_eval, Stages.compose_eval]
  exact start.result ok

end
end Alias29.U2752.SignerLog.Scan.TargetStages
