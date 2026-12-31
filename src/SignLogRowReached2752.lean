import SignLogRowEarlier2752

namespace Uniform2752.GiveUp.LogRows
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.SignRows (Stages idx)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (FirstPass)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

variable {O Out : Type}

structure Reached (i : Fin 4) (p : Place) (S : Stages O Out) (h : Hash) : Prop where
  third : i.val < 3 → (S.r3 h p).2.1 = true
  second : i.val < 2 → (S.r2 h p).2.1 = true
  first : i.val < 1 → (S.r1 h p).2.1 = true

theorem Prior.reached {i : Fin 4} {p : Place} {S : Stages O Out} {t h : Hash}
    (prior : Prior i p S t h) {st : Stage}
    (atRow : idx st = i.val) (stop : S.outcome t p = Sum.inl st) :
    Reached i p S h := by
  refine ⟨fun hi => ?_,fun hi => ?_,fun hi => ?_⟩
  · rw [← prior.third hi]
    by_contra fail
    rw [Stages.outcome,if_neg fail] at stop
    cases stop
    change 3 = i.val at atRow
    omega
  · rw [← prior.second hi]
    by_contra fail
    rw [Stages.outcome,if_neg fail] at stop
    split at stop <;> cases stop <;> simp [idx] at atRow <;> omega
  · rw [← prior.first hi]
    by_contra fail
    rw [Stages.outcome,if_neg fail] at stop
    split_ifs at stop <;> cases stop <;> simp [idx] at atRow <;> omega


variable {D : Finset Query} {i : Fin 4} {p : Place}
    {s : MachineState} {S : Salt → BitVec 256 → Stages O Out}
    {visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}

def fixedStages (s : MachineState) (S : Salt → BitVec 256 → Stages O Out)
    (n : ℕ) (u : D → Ans) (a : BitVec 256) : Stages O Out :=
  S (Loop.nonce (Loop.baseOf s (extend D ∅ u)) (2^25) n) a

theorem failed_local (r : Phys.ReplayFacts s visit S (C s D) (R D))
    (n : ℕ) (x : RetryPrefix.Env D (2^25)) (a : BitVec 256)
    (u : D → Ans) (v ref : R D i.val p → Ans)
    (bad : failed s S n x a p i ((place (R D i.val p)).install u v)) :
    let tape := Function.update x.2 (Refresh.pos (2^25) n) a
    let F := fixedStages s S n u a
    let h := oracleAt s n u tape ref
    Reached i p F h ∧ localFailure i p F (oracleAt s n u tape v) h := by
  let tape := Function.update x.2 (Refresh.pos (2^25) n) a
  let sa := Loop.nonce (Loop.baseOf s (extend D ∅ u)) (2^25) n
  have hs : outside D i p (seed s) := fun j => noSeedR s _ _ _ j.property
  have e : Loop.baseOf s (extend D ∅ ((place (R D i.val p)).install u v)) =
      Loop.baseOf s (extend D ∅ u) := by
    unfold Loop.baseOf
    rw [extend_out u v hs]
  obtain ⟨st,atRow,stop⟩ := bad
  rw [e] at stop
  have prior := (earlier_of_replay r i p sa a (oracleAt s n u tape ref)).prior
    (t := oracleAt s n u tape v) (fun _ off => oracle_out s n u tape v ref off)
  exact ⟨prior.reached atRow stop,prior.failure atRow stop⟩

end
end Uniform2752.GiveUp.LogRows
