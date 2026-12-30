import SignLogRowInput2752
import SignLogRowRegions2752

namespace Uniform2752.GiveUp.LogRows
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Uniform2752.Digest (Place)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
attribute [local irreducible] seed stream message

variable {D : Finset Query} {i : Fin 4} {p : Place}
    (s : MachineState) (n : ℕ) (u : D → Ans) (tape : Fin (2^25) → Ans)
    (v w : R D i.val p → Ans)

def outside (D : Finset Query) (i : Fin 4) (p : Place) (q : Query) :=
  ∀ j : R D i.val p, j.val.val ≠ q

theorem extend_out {q : Query} (off : outside D i p q) :
    extend D ∅ ((place (R D i.val p)).install u v) q = extend D ∅ u q := by
  by_cases h : q ∈ D
  · let d : D := ⟨q,h⟩
    have away : ¬ ∃ j, (place (R D i.val p)).pick u j = d := by
      rintro ⟨j,e⟩
      exact off j (congrArg Subtype.val e)
    have un : (place (R D i.val p)).install u v d = u d := dif_neg away
    simp only [extend,dif_pos h]
    exact congrArg (fun z : Ans => ((∅ : RCache) q).getD z) un
  · simp only [extend,dif_neg h]

def oracleAt : Hash := Refresh.prefixHash s n ((place (R D i.val p)).install u v,tape)

theorem oracle_out {q : Query} (off : outside D i p q) :
    oracleAt s n u tape v q = oracleAt s n u tape w q := by
  have hs : outside D i p (seed s) := fun j => noSeedR s _ _ _ j.property
  simp only [oracleAt,Refresh.prefixHash,index,hide,extend_out u v hs,extend_out u w hs,
    extend_out u v off,extend_out u w off]

end
end Uniform2752.GiveUp.LogRows


namespace Uniform2752.GiveUp.LogRows
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Uniform2752.SignRows (Stages idx)
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

variable {D : Finset Query} {i : Fin 4} {p : Place} {O Out : Type}
  {S : Stages O Out} {t h : Hash}

structure Earlier (D : Finset Query) (i : Fin 4) (p : Place) (S : Stages O Out)
    (h : Hash) : Prop where
  third : i.val < 3 → ∀ q ∈ Asked.calls h (S.s3 p), outside D i p q
  second : i.val < 2 → ∀ q ∈ Asked.calls h (S.s2 p (S.r3 h p).2.2), outside D i p q
  first : i.val < 1 → ∀ q ∈ Asked.calls h (S.s1 p (S.r2 h p).2.2), outside D i p q

structure Prior (i : Fin 4) (p : Place) (S : Stages O Out) (t h : Hash) : Prop where
  third : i.val < 3 → S.r3 t p = S.r3 h p
  second : i.val < 2 → S.r2 t p = S.r2 h p
  first : i.val < 1 → S.r1 t p = S.r1 h p

theorem Earlier.prior (e : Earlier D i p S h)
    (same : ∀ q, outside D i p q → t q = h q) : Prior i p S t h := by
  have three (hi : i.val < 3) : S.r3 t p = S.r3 h p :=
    Asked.eval_on_calls _ _ _ fun q call => same q (e.third hi q call)
  have two (hi : i.val < 2) : S.r2 t p = S.r2 h p := by
    unfold Stages.r2
    rw [three (by omega)]
    exact Asked.eval_on_calls _ _ _ fun q call => same q (e.second hi q call)
  refine ⟨three,two,fun hi => ?_⟩
  unfold Stages.r1
  rw [two (by omega)]
  exact Asked.eval_on_calls _ _ _ fun q call => same q (e.first hi q call)

def localFailure (i : Fin 4) (p : Place) (S : Stages O Out) (t h : Hash) : Prop :=
  match i.val with
  | 0 => (evalWithAnswerFn t (S.s0 p (S.r1 h p).2.2)).2 = none
  | 1 => (evalWithAnswerFn t (S.s1 p (S.r2 h p).2.2)).2.1 = false
  | 2 => (evalWithAnswerFn t (S.s2 p (S.r3 h p).2.2)).2.1 = false
  | _ => (evalWithAnswerFn t (S.s3 p)).2.1 = false

theorem Prior.failure (prior : Prior i p S t h) {st : Stage}
    (atRow : idx st = i.val) (stop : S.outcome t p = Sum.inl st) :
    localFailure i p S t h := by
  obtain ⟨a,b,c⟩ := Phys.failed stop
  cases st
  · have eq : i.val = 0 := atRow.symm
    have z : (S.r0 t p).2 = none := by
      unfold Stages.outcome at stop
      split at stop
      case isFalse => cases stop
      split at stop
      case isFalse => cases stop
      split at stop
      case isFalse => cases stop
      split at stop
      · contradiction
      · assumption
    unfold Stages.r0 at z
    rw [prior.first (by omega)] at z
    simpa only [localFailure,eq] using z
  · have eq : i.val = 1 := atRow.symm
    have z := (c rfl).2.2
    unfold Stages.r1 at z
    rw [prior.second (by omega)] at z
    simpa only [localFailure,eq] using z
  · have eq : i.val = 2 := atRow.symm
    have z := (b rfl).2
    unfold Stages.r2 at z
    rw [prior.third (by omega)] at z
    simpa only [localFailure,eq] using z
  · have eq : i.val = 3 := atRow.symm
    simpa only [localFailure,eq,Stages.r3] using a rfl

end
end Uniform2752.GiveUp.LogRows
