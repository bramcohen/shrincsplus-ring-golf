import SignLogOwnerCallSites2752

/-! Paired scan and append starting at the physical owner call sites.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogHeads.Append (Chain loaded Accept)
open Alias29.U2752.LogHeads.Scan (selected exhausted found)
open SignerLog (image)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t : MachineState} {xs : List Word} {q : Word}

theorem both_appends (pc : s.pc = h.seek+528) (other : t.pc = h.seek+528)
    (l : Indexed (appending h s) xs q) (r : Indexed (appending h t) xs q)
    (a : Candidates (appending h s) (appending h t) xs) :
    ∃ u v i j, Steps SignerLog.image s i i u ∧ Steps SignerLog.image t j j v ∧ i ≤ 2568 ∧ j ≤ 2568 ∧
      Appended (LogHeads.Append.loaded (appending h s)) (LogHeads.Append.loaded (appending h t)) u v q xs ∧
      (Accept s xs 256 → u.pc = h.seek+576) ∧ (¬ Accept s xs 256 → u.pc = h.miss) := by
  obtain ⟨u,v,i,j,first,second,li,rj,out⟩ := paired_entry a l r
  exact ⟨u,v,1+i,1+j,(call_append pc).trans first,(call_append other).trans second,
    by omega,by omega,out,append_return out.left⟩

theorem both_scans (pc : s.pc = h.seek+152) (other : t.pc = h.seek+152)
    (l : LogHeads.Scan.Ready (scanning h s)) (r : LogHeads.Scan.Ready (scanning h t))
    (node : t.getReg .x4 = s.getReg .x4)
    (a : Chain s (selected s) xs q) (b : Chain t (selected t) xs q) :
    ∃ u v i j, Steps SignerLog.image s i i u ∧ Steps SignerLog.image t j j v ∧ i ≤ 14 ∧ j ≤ 14 ∧
      Scanned (scanning h s) (scanning h t) u v xs ∧
      u.pc = (if xs = [] then h.seek+204 else h.seek+176) := by
  have left : Chain (scanning h s) (selected (scanning h s)) xs q :=
    a.keep (t := scanning h s) rfl
  have right : Chain (scanning h t) (selected (scanning h t)) xs q :=
    b.keep (t := scanning h t) rfl
  obtain ⟨u,v,i,j,first,second,li,rj,out⟩ := paired_scan l r rfl node left right
  refine ⟨u,v,1+i,1+j,(call_scan pc).trans first,(call_scan other).trans second,
    by omega,by omega,out,?_⟩
  have link : (scanning h s).getReg .x1 = h.seek+152+4 := by
    rw [scanning,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]
  cases xs with
  | nil => exact (exhausted left out.left).1.trans (by rw [link]; cases h <;> decide)
  | cons p ps =>
    rw [if_neg (show p::ps ≠ [] by simp)]
    exact (found left out.left).1.trans (by rw [link]; cases h <;> decide)

#print axioms both_appends
#print axioms both_scans
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
