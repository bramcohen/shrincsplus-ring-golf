import SignLogRecordedAddress2752

/-! See SignLogRecordedOpening2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.CapIssue.Recorded
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.LogCap (VisitProgram answer saltAt)
open Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open Alias29.U2752.SignerLog.Reader
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.PhysSelect (addrEq excluded)
open Uniform2752.GiveUp.Phys (selectPhys selectPhys_some)
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig Starts DigTab opening)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
attribute [local irreducible] Alias29.Contest.SaltWire.index Alias29.Contest.SaltWire.hide

variable {sk : SecretKey} {m : Message} {h : Hash} {tag : Mark} {z : MachineState}
    {i j : Nat} {fs : History Place} {L : Records} {p : Place}

variable {V : VisitProgram}
variable {K : Place → Bool} {D : Dig} {r : Starts} {H : DigTab}

def Agrees (z : MachineState) (h : Hash) (tag : Mark) (m : Message)
    (i : Nat) (K : Place → Bool) (D : Dig) (r : Starts) (H : DigTab) : Prop :=
  i < D.T ∧ D.line (r m) i = saltAt z h i ∧
  ∀ u ≤ i, H (D.line (r m) u,m) =
    (pick tag (answer z h u)).bind fun q => if K q then some (answer z h u).toFin else none

theorem Ledger.lookup (d : Ledger z h tag V i j fs L)
    (sel : selectPhys tag fs (answer z h i) = some p) (keep : K p = true)
    (outside : ∀ q, K q = true → ¬ excluded fs q)
    (agree : Agrees z h tag m i K D r H) :
    opening D r H m = some (saltAt z h i,(answer z h i).toFin) := by
  have win := (d.planPast outside).winner sel keep D r H m agree.1 agree.2.2
  rw [win.lookup,agree.2.1] <;> rfl

def LocalSuccess (sk : SecretKey) (m : Message) (z : MachineState)
    (h : Hash) (tag : Mark) (i : Nat) (K : Place → Bool) : Prop :=
  ∀ u < i, ∀ q, pick tag (answer z h u) = some q → K q = true →
    evalWithAnswerFn h (visit sk m (saltAt z h u) (answer z h u) q) = Sum.inr ()

theorem Ledger.noEarlier (d : Ledger z h tag (visit sk m) i j fs L)
    (good : LocalSuccess sk m z h tag i K) {u : Nat} (lt : u < i)
    (hit : pick tag (answer z h u) = some p) (keep : K p = true) : False := by
  obtain ⟨e,mem,_,same⟩ := d.cover lt hit
  obtain ⟨src,bad⟩ := d.source e mem
  by_cases owner : e.2.2 = Stage.owner
  · rw [owner] at same
    change p = e.2.1 at same
    subst p
    have yes := good e.1 (d.before e mem) _ src keep
    cases bad.symm.trans yes
  · have fail := Replay.upperSharedFailure bad same owner (saltAt z h u) (answer z h u)
    cases fail.symm.trans (good u lt p hit keep)

theorem Trace.lookupLocal (tr : Trace z h tag (visit sk m) i j fs)
    (sel : selectPhys tag fs (answer z h i) = some p) (keep : K p = true)
    (good : LocalSuccess sk m z h tag i K) (agree : Agrees z h tag m i K D r H) :
    opening D r H m = some (saltAt z h i,(answer z h i).toFin) := by
  obtain ⟨L,A,d,_,words,past,_,pickA,on,prior,last⟩ := tr.writer sel
  have cells (u : Nat) (le : u ≤ i) : H (D.line (r m) u,m) = A.scan.cell u := by
    rw [agree.2.2 u le]
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · rw [last,(selectPhys_some sel).1,Option.bind_some,if_pos keep]
    · rw [prior u lt]
      cases hit : pick tag (answer z h u) with
      | none => rfl
      | some q =>
        have off : K q ≠ true := d.noEarlier good lt hit
        rw [Option.bind_some,if_neg off]
  have win := past.winner pickA on D r H m agree.1 cells
  rw [win.lookup,agree.2.1]
  change some (_, (A.word i).toFin) = _
  rw [words]
#print axioms Agrees
#print axioms LocalSuccess

#print axioms Ledger.lookup
#print axioms Ledger.noEarlier
#print axioms Trace.lookupLocal
end Alias29.U2752.SignerLog.CapIssue.Recorded
end
