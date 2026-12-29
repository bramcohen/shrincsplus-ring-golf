import Uniform2752JoinBatchActive

/-! Commit the one physical insertion selected in a recovery scan,
including the possibility that x26 changes. -/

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

theorem Active.issue (q : Hash) (h : Active l i init s nx ny) (win : Window l i s nx ny)
    (free : delivered s l i < capacity l i) (hit : Found l i s) :
    ∃ t, Run q s t 1 ∧ Prefix l i s t ∧ Active l i init t nx ny ∧ Window l i t nx ny ∧
      t.pc = seekPC l ∧ delivered t l i = delivered s l i+1 ∧ stepAt t i = stepAt s i := by
  have lo := h.lo
  have kids := h.kids
  have hi : i < count l := by omega
  have lh : 2*i < count l := by omega
  obtain ⟨pair,table⟩ := h.row.internal lo hi h.focus (by omega) free
    (hit.left.entry lh (h.graph.bound _ (by omega) lh))
    (hit.right.entry kids (h.graph.bound _ (by omega) kids))
  obtain ⟨t,path,ins,a⟩ := JoinPick.issue_any q (.lower (LowerFrames.site l)) hit.pc pair table
  have wr := Write.internal ins a
  have patch := wr.patch hi h.focus h.row free
  have pre := wr.prefix hi h.focus h.row free
  obtain ⟨row,added⟩ := wr.active lo hi h.focus h.row free
  obtain ⟨step,cur⟩ := wr.keeps_cursor hi h.focus h.row
  have := count_le l
  have addr := h.focus.address hi
  have bound : (s.getReg .x4).toNat < 0xc0000 := by unfold base at addr;omega
  have g := h.graph.insert (by omega) bound hi (by omega) table
    (h.row.pointers h.focus hi).1 ins hit.left hit.right kids
  refine ⟨t,path,pre,h.next pre (wr.focus h.focus) ((wr.regs _ (by decide)).trans h.mode)
    row (by omega) ?_,?_,?_,added,step⟩
  · apply graph_counts g
    intro j low high
    unfold bump
    split
    · subst j;exact added.symm
    · rw [delivered,delivered,patch.frames hi high (by omega) _ (by omega) (by omega)
        ⟨by unfold base;omega,by unfold base;omega⟩]
  · constructor
    · rw [drawsAt,step,cur];exact win.limit
    · rw [step,cur];exact win.suffix
  · rw [ins.pc,OwnerMatched.destination,h.mode,if_neg (by decide),if_pos rfl]

#print axioms Active.issue
end
end Alias29.U2752.JoinSweep.Physical
