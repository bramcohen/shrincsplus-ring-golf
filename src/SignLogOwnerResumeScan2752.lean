import SignLogOwnerCallCharge2752
import SignLogOwnerScanFrames2752
import SignLogOwnerScanTail2752

/-! Common scan result, including the next selected suffix.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (PairedInventory)
open Stores.Owner.LogRows
open Stores.OwnerOffer (Entry)
open PathWire (Occupied)
open Alias29.U2752.LogHeads.Append (Chain)
open Alias29.U2752.LogHeads.Scan (selected cur)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {d : Height} {c : Nat → Nat}
  {xs : List Word} {q : Word} {h : Hash}

structure AtScan (d : Height) (s : MachineState) : Prop where
  pc : s.pc = d.seek+152
  root : s.getReg .x4 = 0x101040
  ready : LogHeads.Scan.Ready (scanning d s)

structure AfterScan (h : Hash) (d : Height) (c : Nat → Nat) (s t u v : MachineState)
    (xs : List Word) (q : Word) : Prop where
  left : Charge h s u 0 14
  right : Charge h t v 0 14
  out : Scanned (scanning d s) (scanning d t) u v xs
  pc : u.pc = (if xs = [] then d.seek+204 else d.seek+176)
  frames : PairedInventory d c u v
  tail : ∀ x ys, xs = x::ys → Alias29.U2752.LogHeads.Scan.selected u = x+28 ∧ Alias29.U2752.LogHeads.Scan.selected v = x+28 ∧
    Chain u (Alias29.U2752.LogHeads.Scan.selected u) ys q ∧ Chain v (Alias29.U2752.LogHeads.Scan.selected v) ys q

theorem resume_scan (h : Hash) (frames : PairedInventory d c s t)
    (l : AtScan d s) (r : AtScan d t)
    (a : Chain s (Alias29.U2752.LogHeads.Scan.selected s) xs q) (b : Chain t (Alias29.U2752.LogHeads.Scan.selected t) xs q)
    (live : ∀ x ∈ xs, Occupied d c s x) :
    ∃ u v, AfterScan h d c s t u v xs q := by
  obtain ⟨u,v,left,right,out,pc⟩ :=
    charge_scans h l.pc r.pc l.ready r.ready (r.root.trans l.root.symm) a b
  obtain ⟨first,second⟩ := out.off l.root
  refine ⟨u,v,left,right,out,pc,off_frames (s := s) (t := t) first second frames,?_⟩
  rintro x ys rfl
  have used : ∀ z ∈ x::ys, Entry z := fun z hz => (live z hz).entry frames.left
  have ls : (cur s).toNat < 0x104000 := by rw [cur,l.root]; decide
  have rs : (cur t).toNat < 0x104000 := by rw [cur,r.root]; decide
  obtain ⟨ul,ua⟩ := scan_suffix l.ready out.left (a.keep (t := scanning d s) rfl) used ls
  obtain ⟨vr,vb⟩ := scan_suffix r.ready out.right (b.keep (t := scanning d t) rfl) used rs
  exact ⟨ul,vr,ua,vb⟩

#print axioms resume_scan
end Alias29.U2752.SignerLog.Scan.TargetStages
