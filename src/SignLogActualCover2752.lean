import SignLogHT2Progress2752
import SignLogStoppedLink2752
import SignLogMarkTail2752
import RunOutputFailure

/-! The signer's actual pair determines the physical loop. The startup
and paid path hypotheses are local to each fixed hash and successful root.
See SignLogActualCover2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Alias29.U2752.Top (root scanFull)
open Alias29.U2752.Signer.Scan (Records Invariant)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.GiveUp.Phys (jobPhys)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {sk : SecretKey} {m : Message} {h : Hash} {v : MachineState}
    {a b : ℕ} {mark : Digest.Mark} {inv : Invariant}

def frontSteps (sk : SecretKey) (m : Message) (h : Hash) :=
  (evalWithAnswerFn h (selfRunUntil image (fun s => s.pc = 0x1238) CYCLE_LIMIT
    (tailEntry sk m))).2.steps

theorem Started.link (start : Started sk m h v) :
    ExitLink image h (tailEntry sk m) v (frontSteps sk m h) := by
  have ev := start.state
  rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at ev
  rw [← ev]
  exact stopped_link image h (fun s => s.pc = 0x1238) CYCLE_LIMIT (tailEntry sk m)

def Room (a b : ℕ) : Prop :=
  a + (396 * 2^25 + (6222+b)*26) ≤ CYCLE_LIMIT

theorem example_room : Room (2^30) (2000000000 - 6222) := by
  unfold Room
  decide +kernel

structure Front (sk : SecretKey) (m : Message) (h : Hash) (mark : Digest.Mark)
    (inv : Invariant) (v : MachineState) (a : ℕ) : Prop where
  start : Started sk m h v
  cost : frontSteps sk m h ≤ a
  record : Records inv
  live : Live' (tailEntry sk m) h mark inv (2^25) 26 ([],fun _ => 0) v

theorem Front.gaveUp (front : Front sk m h mark inv v a)
    (lower : LowerPaths (tailEntry sk m) h mark inv v b) (room : Room a b)
    (miss : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none) :
    RetryPrefix.gaveUp (jobPhys mark (visit sk m)) m (tailEntry sk m) (2^25) 26 h = true := by
  apply (RetryPrefix.gaveUp_iff _ _ _ _ _ _).2
  by_contra no
  have ok : WillIssue (tailEntry sk m) h m mark (visit sk m) (2^25) 26 [] :=
    Bool.eq_false_iff.mpr no
  have done := issue_fuel front.record (tailLoaded sk m)
    (lower.paid front.start front.record) front.live ok
  have actual : Succeeds image h (tailEntry sk m) CYCLE_LIMIT :=
    (front.start.link.weaken front.cost).success done room
  exact (sub.run_output_eq_none_iff h .sign (sk,m)).mp miss (actual CYCLE_LIMIT le_rfl)

theorem actualCover (paths : ∀ (h : Hash) (p : Node × Node),
    evalWithAnswerFn h (root scanFull sk) = some p →
    ∃ inv v a b, Front sk m h (Signer.TopTokens.mark p) inv v a ∧
      LowerPaths (tailEntry sk m) h (Signer.TopTokens.mark p) inv v b ∧ Room a b) :
    ActualCover sk m := by
  intro h p pair miss
  obtain ⟨inv,v,a,b,front,lower,room⟩ := paths h p pair
  exact front.gaveUp lower room miss

#print axioms Started.link
#print axioms example_room
#print axioms Front.gaveUp
#print axioms actualCover
end
end Alias29.U2752.SignerLog.Scan.TargetStages
