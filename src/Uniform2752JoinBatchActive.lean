import Uniform2752JoinBatchWindow
import Uniform2752JoinBatchTip
import Uniform2752JoinRowRead

/-! One active internal row and the two child arrays that remain
installed until both stages of its recovery have finished. -/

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

structure Active (l : Layer) (i : Nat) (init s : MachineState) (nx ny : Nat) : Prop where
  lo : 2 ≤ i
  kids : 2*i+1 < count l
  focus : Focus s i
  mode : s.getReg .x7 = 1
  row : RowFrame l i s
  grow : delivered init l i ≤ delivered s l i
  graph : Graph l (delivered s l) s
  left : ∃ xs, Published l (2*i) init s nx xs
  right : ∃ ys, Published l (2*i+1) init s ny ys

theorem Active.next (h : Active l i init s nx ny) (pfx : Prefix l i s t)
    (cur : Focus t i) (mode : t.getReg .x7 = 1) (row : RowFrame l i t)
    (grow : delivered s l i ≤ delivered t l i) (g : Graph l (delivered t l) t) :
    Active l i init t nx ny := by
  obtain ⟨xs,left⟩ := h.left
  obtain ⟨ys,right⟩ := h.right
  have := h.lo
  have := h.kids
  exact ⟨h.lo,h.kids,cur,mode,row,h.grow.trans grow,g,
    ⟨xs,left.outside pfx.outside (by omega) (by omega)⟩,
    ⟨ys,right.outside pfx.outside (by omega) h.kids⟩⟩

theorem Active.scan (h : Active l i init s nx ny) (pc : s.pc = seekPC l)
    (win : Window l i s nx ny) :
    ∃ t c, Steps Signer.image s c c t ∧
      ((t.pc = loc (seekPC l) (LowerSeek.fullIndex (seekPC l)) ∧ Same s t) ∨
       (delivered s l i < capacity l i ∧ stepAt s i < nx+ny ∧
        JoinPick.RawExit (seekPC l) s t (start l (2*i)) (start l (2*i+1)) nx ny (stepAt s i))) := by
  have lo := h.lo
  have kids := h.kids
  have hi : i < count l := by omega
  have := count_le l
  have focus := h.focus
  have family : Family l i s :=
    ⟨by omega,kids,focus.frame,h.row.kids.trans (if_pos (by omega))⟩
  have ne : TopSeek.root s = false := by
    apply beq_eq_false_iff_ne.mpr
    intro eq
    have pos := focus.address hi
    rw [eq,focus.root] at pos
    change 0x92040 = base i at pos
    unfold base at pos
    omega
  have node : TopSeek.tip s = false := by
    cases e : TopSeek.tip s
    · rfl
    have := (h.row.is_tip hi ⟨pc,focus.frame⟩).mp e
    omega
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  have lh := left.complete (by omega)
  have rh := right.complete kids
  obtain ⟨step,cur⟩ := frame_cursor hi focus.frame
  have lim := win.limit
  unfold drawsAt at lim
  have fit : fieldNat s 0+1 < 2^32 := by
    have := lh.high
    have := rh.high
    omega
  obtain ⟨t,c,path,exit⟩ := JoinPick.batch_scan (LowerFrames.site l) pc
    (by rw [focus.frame];exact heap_span (by omega)) ne node (by rw [TopSeek.batch,h.mode];rfl)
    (win.raw family lh rh) (u := start l (2*i)) (v := start l (2*i+1))
    (by rw [family.ptr];exact lh) (by rw [family.ptr,next_frame];exact rh) fit
  refine ⟨t,c,path,?_⟩
  rcases exit with ⟨here,keep,reg⟩|⟨free,more,res⟩
  · exact .inl ⟨here,reg,keep⟩
  have lt : delivered s l i < capacity l i := by
    have size := h.row.size
    have fullEq := h.row.at_capacity hi ⟨pc,focus.frame⟩
    rw [free] at fullEq
    exact Nat.lt_of_le_of_ne size (by intro eq;cases fullEq.mpr eq)
  exact .inr ⟨lt,by split at lim <;> omega,by rw [step];exact res⟩

#print axioms Active.scan
end
end Alias29.U2752.JoinSweep.Physical
