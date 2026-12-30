import SignLogFailureReplay2752
import SignLogRecordedEarliest2752

/-! See SignLogFailureReplay2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.CapIssue.Recorded
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.LogCap (answer saltAt)
open Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open Alias29.U2752.SignerLog.Reader
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.PhysSelect (addrEq)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
attribute [local irreducible] Alias29.Contest.SaltWire.index Alias29.Contest.SaltWire.hide

variable {sk : SecretKey} {m : Message} {h : Hash} {tag : Mark} {z : MachineState}
    {i j : Nat} {fs : History Place} {L : Records} {p : Place}

theorem Trace.apart (tr : Trace z h tag (visit sk m) i j fs) :
    fs.Pairwise Replay.apart := by
  obtain ⟨L,d⟩ := tr.ledger
  refine Replay.apartOfFailures (sk := sk) (m := m) (h := h) ?_ tr.separated
  intro e he
  rw [← d.entries] at he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  exact ⟨saltAt z h b.1,answer z h b.1,(d.source b hb).2⟩

theorem Ledger.uniqueCover (d : Ledger z h tag (visit sk m) i j fs L)
    (tr : Trace z h tag (visit sk m) i j fs) {u : Nat} (lt : u < i)
    (hit : pick tag (answer z h u) = some p) :
    ∃ e ∈ L, e.1 ≤ u ∧ addrEq e.2.2 p e.2.1 ∧
      ∀ b ∈ L, addrEq b.2.2 p b.2.1 → e = b := by
  obtain ⟨e,he,le,share⟩ := d.cover lt hit
  refine ⟨e,he,le,share,?_⟩
  intro b hb other
  have entry (v : Nat × Place × Stage) (hv : v ∈ L) : v.2 ∈ fs := by
    rw [← d.entries]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  have same : e.2 = b.2 :=
    Replay.coverUnique (r := p) tr.apart (entry e he) (entry b hb) share other
  have eq : e.2.1 = b.2.1 := congrArg Prod.fst same
  have left := (d.source e he).1
  have right := (d.source b hb).1
  refine Prod.ext ?_ same
  exact Nat.le_antisymm (d.first tr he (right.trans (congrArg some eq.symm)))
    (d.first tr hb (left.trans (congrArg some eq)))

theorem Ledger.firstAddress (d : Ledger z h tag (visit sk m) i j fs L)
    (tr : Trace z h tag (visit sk m) i j fs) {e : Nat × Place × Stage}
    (entry : e ∈ L) {u : Nat} (hit : pick tag (answer z h u) = some p)
    (share : addrEq e.2.2 p e.2.1) : e.1 ≤ u := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨b,_,le,_,unique⟩ := d.uniqueCover tr (Nat.lt_trans lt (d.before e entry)) hit
  rw [unique e entry share] at le
  exact Nat.not_lt_of_ge le lt

#print axioms Trace.apart
#print axioms Ledger.uniqueCover
#print axioms Ledger.firstAddress
end Alias29.U2752.SignerLog.CapIssue.Recorded
end
