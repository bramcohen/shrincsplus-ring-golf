import SignRestrict2752
import SignRestrictedPaid2752
import SignRestrictedSites2752

/-! Concrete restricted program for the submitted signer.
See docs/reduction/SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place)
open Uniform2752.KeyTreeSep (QAll)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def guardCalls : Restriction where
  apply := @Asked.restrict
  all := @Asked.restrict_all
  same := @Asked.restrict_trace

namespace Guard
variable (v : MachineState)

def S := guardCalls.stages v
def visit := guardCalls.attempt v

def allowed (m : Message) (r : Salt) (q : Query) : Prop :=
  unpackWord q.2 0 ≠ 3 ∨ q = msg r m

variable (m : Message) (r : Salt) (a : BitVec 256) (p : Place)

theorem third : QAll (allowed m r) ((S v r a).s3 p) :=
  Restriction.tags m r (guardCalls.third v r a p)

theorem second (o : ℕ) : QAll (allowed m r) ((S v r a).s2 p o) :=
  Restriction.tags m r (guardCalls.second v r a p o)

theorem first (o : ℕ) : QAll (allowed m r) ((S v r a).s1 p o) :=
  Restriction.tags m r (guardCalls.first v r a p o)

theorem owner (o : ℕ) : QAll (allowed m r) ((S v r a).s0 p o) :=
  Restriction.tags m r (guardCalls.owner v r a p o)

theorem ownRows : QAll (Restriction.belongs p) (visit v r a p) :=
  guardCalls.ownRows v r a p

variable {v m r a p} {h : Hash}

theorem same (ok : Restriction.Reached h (TargetStages.S v r a) p) :
    Restriction.Same h (visit v r a p) (TargetStages.visit v r a p) :=
  guardCalls.sameAttempt ok

theorem paid {sk : SecretKey} {T : Tariff} {mark : Digest.Mark}
    (range : Restriction.LiveRange v (initialState images2752 .sign (sk,m)) h mark)
    (work : VisitData.StageTasks (program v) T (initialState images2752 .sign (sk,m)) h mark m) :
    let z := initialState images2752 .sign (sk,m)
    PaidOnly z h mark (VisitData.inv z h mark)
      (bridge2 T mark (visit v) m z (SaltWire.hide z h)) := by
  have loaded := (Alias29.Images.StartupGuard.initial_inputs images2752 sk m rfl rfl
    layout_ok size_lt_limit).message
  exact VisitData.paid (input := (sk,m)) ((guardCalls.transfer loaded range work).pair loaded).remaining

end Guard
end
end Alias29.U2752.Signer.Scan.TargetStages
