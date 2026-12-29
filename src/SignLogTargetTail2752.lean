import SignLogStageReach2752
import SignLogJointTail2752
import SignLogTargetDomain2752
import SignLogRowRegions2752
import SignStartupGuard
import SignLogRowRate2752

/-! The frame rate and image cover imply the joint tail on the target stages.
The guarded stage programs exclude the whole salt-message family. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752.MaskClasses (row2752)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.KeyTreeSep (KeyWord QAll footprint_of_qall not_keyWord_message)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
attribute [local irreducible] footprint seed message index stream

variable (sk : SecretKey) (m : Message) {D : Finset Query}

def tailEntry := initialState sub .sign (sk,m)

theorem tailLoaded : Loop.Loaded (tailEntry sk m) m :=
  (Alias29.Images.StartupGuard.initial_inputs sub sk m rfl rfl layout_ok size_lt_limit).message

def guardAt (j : ℕ) (p : Digest.Place) := permitted (LogRows.addr j p)

theorem guarded : LogPrefix.Guarded guardAt (S sk m) :=
  ⟨stage3 sk m,stage2 sk m,stage1 sk m,stage0 sk m⟩

theorem zones (s : MachineState) (D : Finset Query) :
    LogPrefix.Zones s guardAt (LogRows.C s D) (LogRows.R D) := by
  intro j hj p q ok
  have nm : q ∉ Set.range (message s) := by
    rintro ⟨r,e⟩
    change message s r = q at e
    subst q
    exact ok.1 (BitVec.eq_of_toNat_eq (message_tag s r))
  refine ⟨nm, fun hq => ?_⟩
  by_cases key : KeyWord q
  · exact Or.inl (Or.inl key)
  cases e : row2752 q with
  | none => exact Or.inl (Or.inr ⟨e,nm⟩)
  | some b => exact Or.inr ⟨hj,e.trans (congrArg some (ok.2 b e)),key⟩

def tableReach (D : Finset Query) : TableReach (D := D) (tailEntry sk m) (visit sk m) :=
  (LogPrefix.reach (guarded sk m) (compose sk m) (zones (tailEntry sk m) D)).toTable

theorem visitReads (mark : Digest.Mark) (h : Hash) :
    Loop.VisitReads (jobPhys mark (visit sk m)) (tailEntry sk m) (2^25) h :=
  LogPrefix.visit_reads (guarded sk m) (compose sk m) (zones (tailEntry sk m) ∅) mark h

variable {lost : OracleComp HashSpec Bool} {mark : Digest.Mark}
  (keys : QAll KeyWord lost)
  (pool_in : pool (tailEntry sk m) ⊆ D)
  (covers : footprint (liftM (withKeyEvent lost (sub.run .sign (sk,m))) : OracleComp World _) ⊆ D)
  (rate : LogRows.Rate (tailEntry sk m) mark (visit sk m) lost (LogRows.C (tailEntry sk m) D) (LogRows.R D))
  (cover : ∀ h, evalWithAnswerFn h lost = false →
    (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none →
    RetryPrefix.gaveUp (jobPhys mark (visit sk m)) m (tailEntry sk m) (2^25) 26 h = true)

include keys pool_in covers rate cover

theorem weighted :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤
      Pr[fun b => b = false | withRandomOracle lost] *
        ENNReal.ofReal (RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) := by
  refine LogPrefix.joint_weighted (sub := sub) (sk := sk) (m := m)
    (D := D) (Out := Unit) (lost := lost) (mark := mark) (visit := visit sk m)
    (tableReach sk m D) (tailLoaded sk m) pool_in covers ?_
    (fun q hq _ => Or.inl (footprint_of_qall _ _ keys q hq))
    (fun h _ => visitReads sk m mark h) rate cover
  rintro q hq ⟨r,rfl⟩
  exact not_keyWord_message _ _ (footprint_of_qall _ _ keys _ hq)

#print axioms tailLoaded
#print axioms guarded
#print axioms zones
#print axioms tableReach
#print axioms visitReads
#print axioms weighted
end
end Alias29.U2752.SignerLog.Scan.TargetStages
