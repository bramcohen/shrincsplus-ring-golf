import SignLogOwnerPairedSites2752
import SignLogOwnerExit2752
import SignLogRingCharge2752

/-! Account for the paired calls under the stopped and charged semantics.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open Alias29.U2752.LogHeads.Append (Chain Accept loaded)
open Alias29.U2752.LogHeads.Scan (selected)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {s t u : MachineState} {d : Height} {xs : List Word} {q : Word}

theorem call_charge (h : Hash) {i n : Nat} (run : Steps image s i i u) (le : i ≤ n)
    (outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc) : Charge h s u 0 n := by
  have c : Charge h s u 0 i :=
    ⟨fun post ok => .steps run (.next ok),i,Issue.OwnerExit.stopped h run outside,by omega⟩
  exact c.weaken le

theorem charge_full (h : Hash) (pc : s.pc = d.seek+600) :
    Charge h s (s.setPC d.miss) 0 1 :=
  call_charge h (full_exit pc) le_rfl (by change ¬ Direct.inside Issue.OwnerExit.windows d.miss; cases d <;> decide)

theorem charge_appends (h : Hash) (pc : s.pc = d.seek+528) (other : t.pc = d.seek+528)
    (l : Indexed (appending d s) xs q) (r : Indexed (appending d t) xs q)
    (a : Candidates (appending d s) (appending d t) xs) :
    ∃ u v, Charge h s u 0 2568 ∧ Charge h t v 0 2568 ∧
      Appended (Alias29.U2752.LogHeads.Append.loaded (appending d s)) (Alias29.U2752.LogHeads.Append.loaded (appending d t)) u v q xs ∧
      (Accept s xs 256 → u.pc = d.seek+576) ∧ (¬ Accept s xs 256 → u.pc = d.miss) := by
  obtain ⟨u,v,i,j,left,right,li,rj,out,yes,no⟩ := both_appends pc other l r a
  have outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by
    by_cases ok : Accept s xs 256
    · rw [yes ok]; cases d <;> decide
    · rw [no ok]; cases d <;> decide
  exact ⟨u,v,call_charge h left li outside,call_charge h right rj (by rw [out.pc]; exact outside),
    out,yes,no⟩

theorem charge_scans (h : Hash) (pc : s.pc = d.seek+152) (other : t.pc = d.seek+152)
    (l : LogHeads.Scan.Ready (scanning d s)) (r : LogHeads.Scan.Ready (scanning d t))
    (node : t.getReg .x4 = s.getReg .x4)
    (a : Chain s (Alias29.U2752.LogHeads.Scan.selected s) xs q) (b : Chain t (Alias29.U2752.LogHeads.Scan.selected t) xs q) :
    ∃ u v, Charge h s u 0 14 ∧ Charge h t v 0 14 ∧ Scanned (scanning d s) (scanning d t) u v xs ∧
      u.pc = (if xs = [] then d.seek+204 else d.seek+176) := by
  obtain ⟨u,v,i,j,left,right,li,rj,out,dest⟩ := both_scans pc other l r node a b
  have outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by
    rw [dest]
    have exits : ∀ z : Height, (¬ Direct.inside Issue.OwnerExit.windows (z.seek+204)) ∧
        (¬ Direct.inside Issue.OwnerExit.windows (z.seek+176)) := by
      intro z; cases z <;> decide
    split
    · exact (exits d).1
    · exact (exits d).2
  exact ⟨u,v,call_charge h left li outside,call_charge h right rj (by rw [out.pc]; exact outside),
    out,dest⟩

#print axioms call_charge
#print axioms charge_full
#print axioms charge_appends
#print axioms charge_scans
end Alias29.U2752.SignerLog.Scan.TargetStages
