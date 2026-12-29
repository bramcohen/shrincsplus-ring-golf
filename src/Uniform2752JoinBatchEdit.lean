import Uniform2752JoinBatchActive

/-! The scan writes only the active row's STEP and CUR. -/

namespace Alias29.U2752.JoinSweep.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000


variable {l : Layer} {s t : MachineState} {j i n : Nat}

open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Focus AnyAdded)
open JoinPick (changes)

open Signer.Scan.Attached.Route.LowerCall.Physical (Graph Point bump)
open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Same step_any)
open LowerFrames (seekPC)
open Signer.Scan.RingRows (Run)
open TopSeek (loc)

open Signer.Scan.Attached.Route.LowerCall (Again)
open JoinBand (Band)
open JoinLoop (Updated fieldNat)
variable {q : Hash} {u : MachineState} {m a p : Nat}

open Signer.Scan.Attached.Route.LowerCall.Batch (Listed Grid)
open Uniform2752.Digest (Place)
variable {init : MachineState} {xs ys : List Nat}

open JoinPick (Completed RawCursor)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
open Uniform2752.JoinPartner (width)
variable {nx ny : Nat}

theorem Active.edit (h : Active l i init s nx ny) (write : Updated s t a p) :
    Prefix l i s t ∧ Active l i init t nx ny ∧ delivered t l i = delivered s l i ∧
    stepAt t i = a ∧ cursorAt t i = p := by
  have := h.kids
  have hi : i < count l := by omega
  have e := edit_frame h.graph hi h.focus.frame write
  have pre : Prefix l i s t := by
    refine ⟨e.regs _ (by decide),e.regs _ (by decide),e.regs _ (by decide),e.patch.tree,?_⟩
    intro z v low frame sep
    unfold buffer at sep
    exact e.patch.keep z v low (by omega) (by omega)
  have cur := h.focus
  have focus : Focus t i :=
    ⟨write.frame.trans cur.frame,(e.regs _ (by decide)).trans cur.root,
      (e.regs _ (by decide)).trans cur.ports.mode,(e.regs _ (by decide)).trans cur.ports.src,
      (e.regs _ (by decide)).trans cur.ports.bytes,(e.regs _ (by decide)).trans cur.ports.dst,
      (e.regs _ (by decide)).trans cur.ports.radix⟩
  obtain ⟨step,pos⟩ := frame_cursor hi focus.frame
  exact ⟨pre,h.next pre focus ((e.regs _ (by decide)).trans h.mode)
    (e.active h.lo h.row) (e.same i hi).ge e.graph,e.same i hi,
    step.trans write.step,pos.trans write.cur⟩

theorem Active.found (h : Active l i init s nx ny)
    (hit : s.pc = loc (seekPC l) (LowerSeek.matchedIndex (seekPC l)))
    (left : JoinPick.RawSlot (start l (2*i)) nx (s.getReg .x17))
    (right : JoinPick.RawSlot (start l (2*i+1)) ny (s.getReg .x18)) : Found l i s := by
  obtain ⟨_,lh⟩ := h.left
  obtain ⟨_,rh⟩ := h.right
  obtain ⟨x,hx,eq⟩ := left
  obtain ⟨y,hy,eq'⟩ := right
  exact ⟨hit,h.focus.frame,to_point ⟨x,hx.trans_le lh.issued,eq⟩,
    to_point ⟨y,hy.trans_le rh.issued,eq'⟩⟩

#print axioms Active.edit
#print axioms Active.found
end
end Alias29.U2752.JoinSweep.Physical
