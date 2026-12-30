import SignLogHeadPartner2752
import SignLogOwnerPairedAppend2752

/-! An indexed root scan either advances on both sides or returns
the same partner on both sides. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogHeads.Append (Chain)
open Alias29.U2752.LogHeads.Scan (selected cur scan scanSite exhausted found)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s t u v : MachineState} {p q : Word} {xs : List Word}

structure Scanned (s t u v : MachineState) (xs : List Word) : Prop where
  left : LogHeads.Scan.Result s u
  right : LogHeads.Scan.Result t v
  pc : v.pc = u.pc
  empty : xs = [] → u.mem = s.mem ∧ v.mem = t.mem
  next : ∀ w ws, xs = w::ws →
    u.getReg .x16 = w+32 ∧ v.getReg .x16 = w+32 ∧
    u.mem = (s.setWord32 (cur s) ((w+28).truncate 32)).mem ∧
    v.mem = (t.setWord32 (cur s) ((w+28).truncate 32)).mem

theorem paired_scan (l : LogHeads.Scan.Ready s) (r : LogHeads.Scan.Ready t)
    (link : t.getReg .x1 = s.getReg .x1) (node : t.getReg .x4 = s.getReg .x4)
    (a : Chain s (selected s) xs q) (b : Chain t (selected t) xs q) :
    ∃ u v i j, Steps SignerLog.image s i i u ∧ Steps SignerLog.image t j j v ∧
      i ≤ 13 ∧ j ≤ 13 ∧ Scanned s t u v xs := by
  obtain ⟨u,i,left,hi,lu⟩ := scan scanSite l a
  obtain ⟨v,j,right,hj,rv⟩ := scan scanSite r b
  refine ⟨u,v,i,j,left,right,hi,hj,lu,rv,?_,?_,?_⟩
  · cases xs with
    | nil => rw [(exhausted b rv).1,(exhausted a lu).1,link]
    | cons w ws => rw [(found b rv).1,(found a lu).1,link]
  · rintro rfl
    exact ⟨(exhausted a lu).2,(exhausted b rv).2⟩
  · rintro w ws rfl
    obtain ⟨_,x,first,_⟩ := found a lu
    obtain ⟨_,y,second,_⟩ := found b rv
    rw [cur,node] at second
    exact ⟨x,y,first,second⟩

#print axioms paired_scan
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
