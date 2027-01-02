import SignLogRetainedReadback2752

/-! See SignLogRetainedReadback2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
variable {l : Layer} {I : Inputs} {H G K : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}
  {j k li ri : ℕ} {c : Config}
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (packCell mergeWords StoredTag)
open LowerFrames (count)
open Alias29.U2752.Signer.Scan
variable {t : MachineState} {a : Word} {tag : BitVec 32}

theorem Archive.parent (old : Archive l I h K) (real : Realizes l I K s) (view : View s t)
    (slot : Slot l K j a) (hj : j < count l / 2) :
    let p := Lower.children t a
    packCell t a = PathMerge.parent (h (TopHash.packet
      (mergeWords (hdr l j) I.tree (packCell t p.1,packCell t p.2)))) ∧
    ∃ tag, Tagged l K (2*j) p.1 tag ∧ Tagged l K (2*j+1) p.2 tag := by
  obtain ⟨lo,hi,k,hk,rfl⟩ := slot
  obtain ⟨H,b,u,v,rfl,ext,m,same,eq⟩ := old.internal hk hj
  obtain ⟨value,kids⟩ := readSlot real view lo hi hk
  rw [eq,pairCoreValue,archivePacket] at value
  have ll : 2 ≤ H.lc := by unfold Heap.lc; omega
  have rr : H.lc + 1 < count l := by unfold Heap.lc; omega
  obtain ⟨lv,ltag,ls⟩ := ext.operand real view ll (by omega) m.hli
  obtain ⟨rv,rtag,rs⟩ := ext.operand real view (by omega) rr m.hri
  rw [eq] at kids
  change Lower.children t (recAddr l H.active k) =
    (((recAddr l H.lc u).truncate 32).zeroExtend 64,
     ((recAddr l (H.lc+1) v).truncate 32).zeroExtend 64) at kids
  rw [trunc_ext ls,trunc_ext rs] at kids
  change packCell t (recAddr l H.lc u) = packedRec (H.leftRec u) at lv
  change packCell t (recAddr l (H.lc+1) v) = packedRec (H.rightRec v) at rv
  change Tagged l K H.lc (recAddr l H.lc u) (H.leftRec u).tag at ltag
  change Tagged l K (H.lc+1) (recAddr l (H.lc+1) v) (H.rightRec v).tag at rtag
  rw [same] at ltag
  rw [kids]
  constructor
  · rw [← lv,← rv] at value
    exact value
  · exact ⟨_,ltag,rtag⟩

theorem Archive.siblings (old : Archive l I h K) (real : Realizes l I K s) (view : View s t)
    (slot : Slot l K j a) (hj : j < count l / 2) (deep : 2*j+1 < count l / 2) :
    let p := Lower.children t a
    ∃ tag, StoredTag (packCell t p.1) (LogHeap.modulus l j) tag ∧
      StoredTag (packCell t p.2) (LogHeap.modulus l j) tag := by
  obtain ⟨tag,left,right⟩ := (old.parent real view slot hj).2
  have x := old.tagValue real view left (by omega)
  have y := old.tagValue real view right deep
  rw [show 2*j/2 = j by omega] at x
  rw [show (2*j+1)/2 = j by omega] at y
  exact ⟨tag.toNat,x,y⟩

#print axioms Archive.parent
#print axioms Archive.siblings
end Alias29.U2752.LogHeap.Logical.Traverse
end
