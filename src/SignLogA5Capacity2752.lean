import SignLogA5Base2752
import SignLogA5FirstSteps2752

/-! See SignLogA5Induction2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}

open TopSeek (Kept loc field seekCost root full)
open Stores.Owner.Lazy (frame_span frame_ne)

theorem staticWalk (x : Paid) (l : Steps image s n n u) (r : Steps image t n n v)
    (one : TopSeek.Kept s u) (two : TopSeek.Kept t v)
    (outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc) (eq : v.pc = u.pc) :
    OwnerWalk x.h x.p s t u v n :=
  OwnerWalk.ordinary x.h x.p (cursorStable (fun z _ => congrFun one.mem z))
    (cursorStable (fun z _ => congrFun two.mem z)) l r le_rfl le_rfl outside eq

theorem keptControl (a : Control x s) (l : TopSeek.Kept s u) : Control x u :=
  ⟨(l.regs _ (by decide)).trans a.ctrl,(congrFun l.mem _).trans a.link⟩

theorem fullMiss (eq : h = height x.p) (active : Active h s c) (ctrl : Control x s)
    (pc : s.pc = h.seek) (ptr : s.getReg .x4 = framePtr j) (lo : 1 < j)
    (hi : j < 2*h.count) (done : limitAt s j ≤ endAt s j) :
    ∃ u, Steps image s 5 5 u ∧ TopSeek.Kept s u ∧ MissSite x.caller u := by
  have := width h
  have bound : j < 128 := by omega
  obtain ⟨t,go,here,_,keep⟩ := First.seekRun (h := h) pc (by rw [ptr]; exact frame_span bound)
  have nonroot : root s = false := by
    rw [root,ptr,active.root]
    exact beq_eq_false_iff_ne.mpr (frame_ne lo bound)
  have test : full s = true := by
    unfold limitAt endAt at done
    simp [full,field,ptr,BitVec.ult,Nat.not_lt.mpr done]
  simp only [seekCost,OwnerSeek.seekPC,nonroot,test,Bool.false_eq_true,if_false,if_true] at go here
  have step := Stores.Owner.LogRows.full_exit (h := h) (s := t) here
  have after := keptControl ctrl keep
  exact ⟨t.setPC h.miss,go.trans step,⟨keep.regs,keep.mem⟩,by
    change h.miss = x.caller.pc 55
    rw [eq]; exact x.missPC,after.ctrl,after.link,(keep.regs _ (by decide)).trans active.base⟩

theorem Seeking.full (node : Seeking x A c L s t j) (eq : h = height x.p)
    (lo : 1 < j) (done : limitAt s j ≤ endAt s j) : Within x a b s t (rank A c L s j) := by
  have b := node.both
  have other : limitAt t j ≤ endAt t j := by
    rw [b.ctx.desc.limits j node.lo node.hi,b.ok.book.frames.finish node.lo node.hi]
    exact done
  obtain ⟨u,l,f,one⟩ := fullMiss eq b.left b.ctrl node.pc node.ptr lo node.hi done
  obtain ⟨v,r,g,two⟩ := fullMiss eq b.right b.ctrl' node.pc' node.ptr' lo node.hi other
  have walk := staticWalk x l r f g
    (by rw [one.pc]; generalize x.caller = tree; cases tree <;> decide) (two.pc.trans one.pc.symm)
  have := Reserve.floor A c L s j
  refine Within.prepend (M := 7) ?_ walk (by omega)
  exact heapMiss x.h x.p one two (by omega) (by omega)

theorem Seeking.fullBlocks (node : Seeking x A c L s t j) (eq : h = height x.p)
    (lo : 1 < j) (done : limitAt s j ≤ endAt s j) : OwnerBlockRun (SuccessAt x a b) x.h x.p s (blockAllowance c L s) := by
  have w := node.both
  obtain ⟨u,l,kept,one⟩ := fullMiss eq w.left w.ctrl node.pc node.ptr lo node.hi done
  have out : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by
    rw [one.pc]
    generalize x.caller = tree
    cases tree <;> decide
  have dry := drySteps (Issue.OwnerExit.stopped x.h l out) l
  have frame : HeapOnly s u := fun q _ => congrFun kept.mem q
  have tail := one.blockRun (P := SuccessAt x a b) x.h x.p
  have whole := tail.prepend (GoodBlocks.dry dry.1 dry.2)
    frame.stable.region.lower frame.stable.quiet.tables frame.stable.kept
  exact whole.weaken (by omega)

#print axioms staticWalk
#print axioms keptControl
#print axioms fullMiss
#print axioms Seeking.full
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
