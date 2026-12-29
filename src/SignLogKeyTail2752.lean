import SignLogTargetTail2752
import SignLogKeyLost2752

/-! The physical signer and shared missing-root event. The finite table can
be chosen after fixing the key and message. See SignLogKeyScan2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.Reuse.Mask (FirstPass)
open Uniform2752.GiveUp.DirectRows (eligible)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
attribute [local irreducible] footprint seed message index stream

variable (sk : SecretKey) (m : Message) (mark : Digest.Mark)
local notation "gate" => (KeygenTie.plan.lost sk)
local notation "startState" => (entry sk m)

/-- Only the active row witnesses from the physical comparison frame. -/
def ActiveRows (D : Finset Query) :=
  ∀ (n k : ℕ) (fs : Loop.History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyPhys startState mark (visit sk m) (fun x => evalWithAnswerFn (extend D ∅ x.1) gate = false)
      (n+1) (k+1) fs x →
    ∀ a p, selectPhys mark fs a = some p →
    ∀ i : Fin 4, eligible fs p i → ∀ w : D → Ans,
      FirstPass i.val (LogRows.R D i.val p) (fun y =>
        LogRows.failed startState (S sk m) n x a p i ((LogRows.place (LogRows.R D i.val p)).install
          (Refresh.paint (lockedRun startState (LogRows.C startState D)
            (footPhys (LogRows.C startState D) (LogRows.R D)) fs) x.1 w) y))

theorem active_rate {D : Finset Query} (ok : Covers D) (fp : ActiveRows sk m mark D) :
    LogRows.Rate startState mark (visit sk m) gate (LogRows.C startState D) (LogRows.R D) :=
  ((logLocations sk m startState ok).input (mark := mark) (lost := gate) (logFlags sk m) fp).bound

def CoversFailure : Prop :=
  ∀ h, evalWithAnswerFn h gate = false →
    (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none →
    RetryPrefix.gaveUp (jobPhys mark (visit sk m)) m startState (2^25) 26 h = true

/-- The table may be enlarged by the row proof as well. -/
def HasRows : Prop :=
  ∀ D : Finset Query, ∃ E : Finset Query, D ⊆ E ∧ Covers E ∧ Nonempty (ActiveRows sk m mark E)

theorem rows_of_all (fp : ∀ D, Covers D → ActiveRows sk m mark D) : HasRows sk m mark := by
  intro D
  obtain ⟨E,subE,ok⟩ := enlarge D
  exact ⟨E,subE,ok,⟨fp E ok⟩⟩

theorem key_weighted (rows : HasRows sk m mark) (cover : CoversFailure sk m mark) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent gate (sub.run .sign (sk,m)))] ≤
      Pr[fun b => b = false | withRandomOracle gate] *
        ENNReal.ofReal (RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) := by
  obtain ⟨E,subE,ok,⟨fp⟩⟩ := rows (pool startState ∪
    footprint (liftM (withKeyEvent gate (sub.run .sign (sk,m))) : OracleComp World _))
  exact weighted sk m (KeygenTie.lost_words sk)
    (fun _ h => subE (Finset.mem_union_left _ h))
    (fun _ h => subE (Finset.mem_union_right _ h)) (active_rate sk m mark ok fp) cover

theorem key_tail (rows : HasRows sk m mark) (cover : CoversFailure sk m mark) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent gate (sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395 := by
  refine (key_weighted sk m mark rows cover).trans ?_
  have h : (RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) ≤ ((1/2^395 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (RetryH.tail _ _ (by norm_num) le_rfl (by norm_num) le_rfl)
  refine (mul_le_of_le_one_left' probEvent_le_one).trans ((ENNReal.ofReal_le_ofReal h).trans_eq ?_)
  norm_num [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow]

#print axioms active_rate
#print axioms rows_of_all
#print axioms key_weighted
#print axioms key_tail
end
end Alias29.U2752.SignerLog.Scan.TargetStages
