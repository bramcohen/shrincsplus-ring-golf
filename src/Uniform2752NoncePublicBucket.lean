import Uniform2752NoncePublicWalk
import SignLogA5ScanOffer2752

/-! NonceTrackedBoundary2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (PairedInventory)
open Stores.Owner.LogRows
open Alias29.U2752.LogHeads.Append (Chain)
open Alias29.U2752.LogHeads.Scan (cur selected)
open PathWire (Occupied)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {d : Height} {c : ℕ → ℕ} {xs : List Word} {q : Word}

theorem publicRootScan (h : Hash) (p : Place) (frames : PairedInventory d c s t)
    (l : AtScan d s) (r : AtScan d t)
    (a : Chain s (Alias29.U2752.LogHeads.Scan.selected s) xs q) (b : Chain t (Alias29.U2752.LogHeads.Scan.selected t) xs q)
    (live : ∀ x ∈ xs, Occupied d c s x) :
    ∃ u v, (∀ g, PublicWalk h g p s t u v 14) ∧ RootScan h p d c s t u v xs q := by
  obtain ⟨u,v,i,j,left,right,li,rj,out,pc⟩ :=
    both_scans l.pc r.pc l.ready r.ready (r.root.trans l.root.symm) a b
  have outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by
    rw [pc]
    split <;> cases d <;> decide
  have off : OffCursor s u ∧ OffCursor t v := out.off l.root
  have walk := OwnerWalk.ordinary h p (cursorStable off.1) (cursorStable off.2)
    left right li rj outside out.pc
  have first := drySteps (Issue.OwnerExit.stopped h left outside) left
  have second := drySteps (Issue.OwnerExit.stopped h right (by rw [out.pc]; exact outside)) right
  have mixed (g : Hash) := PublicWalk.ordinary h g p walk.left walk.right left right li rj outside out.pc
  refine ⟨u,v,mixed,walk,fun g => (mixed g).base,⟨i,first,li⟩,⟨j,second,rj⟩,out,pc,off_frames off.1 off.2 frames,
    fun x hx => cursorLive off.1 (live x hx),?_⟩
  rintro x ys rfl
  have used : ∀ z ∈ x::ys, Stores.OwnerOffer.Entry z := fun z hz => (live z hz).entry frames.left
  have ls : (cur s).toNat < 0x104000 := by rw [cur,l.root]; decide
  have rs : (cur t).toNat < 0x104000 := by rw [cur,r.root]; decide
  obtain ⟨ul,ua⟩ := scan_suffix l.ready out.left (a.keep (t := scanning d s) rfl) used ls
  obtain ⟨vr,vb⟩ := scan_suffix r.ready out.right (b.keep (t := scanning d t) rfl) used rs
  exact ⟨ul,vr,ua,vb⟩

#print axioms publicRootScan
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.LogRows
open Stores.Owner.Heap (PairedInventory headPtr)
open Alias29.U2752.LogHeads (cells)
open Alias29.U2752.LogHeads.Scan (scratch)
open PathWire (Occupied)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {s t u v : MachineState} {d : Height} {c : ℕ → ℕ} {xs : List Word}
  {p q : Word} {h : Hash} {place : Place}

theorem RootScan.publicOffer (f : RootScan h place d c s t u v (p::xs) q)
    (l : ScanCaller d s) (r : ScanCaller d t) (used : Occupied d c s (s.getReg .x20))
    (pass : t.getReg .x7 = s.getReg .x7) (side : t.getReg .x14 = s.getReg .x14)
    (src : t.getReg .x20 = s.getReg .x20) (twins : t.getReg .x26 = s.getReg .x26) (oracle : Hash := h) :
    PublicWalk h oracle place u v (atOffer d u) (atOffer d v) 5 ∧
    Roots d c (atOffer d u) (atOffer d v) ∧
    Station (rootTree d) (atOffer d u) ∧ Station (rootTree d) (atOffer d v) := by
  have off : OffCursor s u ∧ OffCursor t v := f.out.off l.scan.root
  obtain ⟨lu,station⟩ := l.post f.out.left off.1
  obtain ⟨rv,station'⟩ := r.post f.out.right off.2
  have pc : u.pc = d.seek+176 := f.pc.trans (if_neg (by simp))
  have unchanged (x : MachineState) : HeapOnly x (atOffer d x) := fun _ _ => rfl
  have walk := PublicWalk.ordinary h oracle place (unchanged u).stable (unchanged v).stable
    (offerSteps pc lu) (offerSteps (f.out.pc.trans pc) rv) le_rfl le_rfl
    (by change ¬ Direct.inside Issue.OwnerExit.windows (rootTree d).base; cases d <;> decide) rfl
  have eq : CommonWrite u v (atOffer d u) (atOffer d v) := fun _ a => a
  have inv := eq.frames (unchanged u) (unchanged v) f.frames
  have draw : u.getReg .x20 = s.getReg .x20 := f.out.left.regs .x20 (by unfold scratch; decide)
  have seen : Occupied d c (atOffer d u) (u.getReg .x20) := by
    rw [draw]; exact cursorLive off.1 used
  have found : Occupied d c (atOffer d u) p := f.live p (by simp)
  obtain ⟨first,second,_,_⟩ := f.out.next p xs rfl
  have common (i : Reg) (a : i ≠ .x1) (b : i ∉ scratch) (e : t.getReg i = s.getReg i) :
      v.getReg i = u.getReg i := by
    rw [f.out.right.regs i b,f.out.left.regs i b]
    cases i <;> first | exact e | exact absurd rfl a
  have bit := common .x14 (by decide) (by unfold scratch; decide) side
  have source := common .x20 (by decide) (by unfold scratch; decide) src
  refine ⟨walk,⟨inv,?_,?_,?_,?_,common .x7 (by decide) (by unfold scratch; decide) pass,
    common .x26 (by decide) (by unfold scratch; decide) twins⟩,station,station'⟩
  · change Occupied d c (atOffer d u) (orderedLeft u)
    rw [orderedLeft,first,BitVec.add_sub_cancel]
    split <;> assumption
  · change Occupied d c (atOffer d u) (orderedRight u)
    rw [orderedRight,first,BitVec.add_sub_cancel]
    split <;> assumption
  · change orderedLeft v = orderedLeft u
    rw [orderedLeft,orderedLeft,bit,source,first,second]
  · change orderedRight v = orderedRight u
    rw [orderedRight,orderedRight,bit,source,first,second]

#print axioms RootScan.publicOffer
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
