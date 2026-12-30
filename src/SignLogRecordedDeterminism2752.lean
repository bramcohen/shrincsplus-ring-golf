import SignLogRecordedEarliest2752

/-! See SignLogRecordedDeterminism2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.CapIssue.Recorded
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.LogCap (VisitProgram answer saltAt)
open Uniform2752.Digest (Place Mark)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Loop (History)
attribute [local irreducible] Alias29.Contest.SaltWire.index Alias29.Contest.SaltWire.hide

variable {z : MachineState} {h : Hash} {tag : Mark} {V : VisitProgram}
    {i j u k : Nat} {fs gs : History Place} {p q : Place} {L M : Records}

def Won (z : MachineState) (h : Hash) (tag : Mark) (V : VisitProgram)
    (i j : Nat) (fs : History Place) (p : Place) : Prop :=
  Trace z h tag V i j fs ∧ selectPhys tag fs (answer z h i) = some p ∧
  evalWithAnswerFn h (V (saltAt z h i) (answer z h i) p) = Sum.inr ()

theorem Trace.deterministic (left : Trace z h tag V i j fs)
    (right : Trace z h tag V i k gs) : j = k ∧ fs = gs := by
  induction left generalizing k gs with
  | start => cases right; exact ⟨rfl,rfl⟩
  | skip _ miss ih =>
    cases right with
    | skip pre _ => exact ih pre
    | retry pre sel _ =>
      obtain ⟨_,rfl⟩ := ih pre
      cases miss.symm.trans sel
  | retry _ sel bad ih =>
    cases right with
    | skip pre miss =>
      obtain ⟨_,rfl⟩ := ih pre
      cases miss.symm.trans sel
    | retry pre other fail =>
      obtain ⟨rfl,rfl⟩ := ih pre
      obtain rfl := Option.some.inj (sel.symm.trans other)
      obtain rfl := Sum.inl.inj (bad.symm.trans fail)
      exact ⟨rfl,rfl⟩

theorem Won.last (win : Won z h tag V i j fs p)
    (other : Trace z h tag V u k gs) : u ≤ i := by
  induction other with
  | start => exact Nat.zero_le _
  | skip pre miss ih =>
    rcases Nat.lt_or_eq_of_le ih with lt|rfl
    · exact lt
    obtain ⟨_,rfl⟩ := win.1.deterministic pre
    cases miss.symm.trans win.2.1
  | retry pre sel bad ih =>
    rcases Nat.lt_or_eq_of_le ih with lt|rfl
    · exact lt
    obtain ⟨_,rfl⟩ := win.1.deterministic pre
    obtain rfl := Option.some.inj (sel.symm.trans win.2.1)
    cases bad.symm.trans win.2.2

theorem Won.unique (left : Won z h tag V i j fs p) (right : Won z h tag V u k gs q) :
    i = u ∧ j = k ∧ fs = gs ∧ p = q := by
  obtain rfl := Nat.le_antisymm (right.last left.1) (left.last right.1)
  obtain ⟨rfl,rfl⟩ := left.1.deterministic right.1
  exact ⟨rfl,rfl,rfl,Option.some.inj (left.2.1.symm.trans right.2.1)⟩

theorem Won.uniqueLedger (left : Won z h tag V i j fs p) (right : Won z h tag V u k gs q)
    (d : Ledger z h tag V i j fs L) (e : Ledger z h tag V u k gs M) : L = M := by
  obtain ⟨rfl,rfl,rfl,_⟩ := left.unique right
  exact d.unique left.1 e
#print axioms Won

#print axioms Trace.deterministic
#print axioms Won.last
#print axioms Won.unique
#print axioms Won.uniqueLedger
end Alias29.U2752.SignerLog.CapIssue.Recorded
end
