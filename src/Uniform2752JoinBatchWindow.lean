import Uniform2752JoinRowFamily
import Uniform2752JoinBatchScan
import Uniform2752JoinBatchLinks
import Uniform2752JoinBatchGeometry

/-! The saved lengths dominate everything already drawn in the lazy
pass. The remaining partner suffix can therefore be resumed unchanged. -/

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

theorem Published.complete (h : Published l i init s n xs) (hi : i < count l) :
    Completed s (w (base i)) (start l i) n := by
  have := count_le l
  have lim := room hi
  unfold buffer at lim
  have size := h.cap
  have span := heap_span (j := i) (by omega)
  refine ⟨span,?_,?_,by omega,start_align hi⟩
  · rw [TopSeek.first,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      ← JoinBand.low s _ span.1,small (by unfold base;omega),h.first]
  · rw [← read_word s _ span.1,small (by unfold base;omega),h.saved]

structure Window (l : Layer) (i : Nat) (s : MachineState) (nx ny : Nat) : Prop where
  limit : drawsAt s i ≤ nx+ny
  suffix : cursorAt s i ≠ 0 → ∃ k r,
    cursorAt s i = (if stepAt s i%2 = 0 then start l (2*i+1) else start l (2*i))+32*k ∧
    k+r = width nx ny (stepAt s i)

theorem window_start (z : Live l init) (cur : Cursor l init i s) (lo : 2 ≤ i)
    (kids : 2*i+1 < count l) (left : delivered init l (2*i) ≤ nx)
    (right : delivered init l (2*i+1) ≤ ny) : Window l i s nx ny := by
  have := count_le l
  have step : stepAt s i = stepAt init i := by
    apply cur.frames <;> unfold base <;> first | omega | constructor <;> omega
  have atCur : cursorAt s i = cursorAt init i := by
    apply cur.frames <;> unfold base <;> first | omega | constructor <;> omega
  obtain ⟨a,b⟩ := z.state.cursors.seen i (by omega) kids
  unfold drawsAt at a b
  constructor
  · rw [drawsAt,step,atCur];omega
  · rw [step,atCur]
    intro ne
    rw [if_neg ne] at a b
    obtain ⟨k,hk,addr⟩ := z.state.cursors.saved i (by omega) kids ne
    refine ⟨k,(stepAt init i+1)/2-k,addr,?_⟩
    unfold width
    split_ifs <;> omega

theorem Window.raw (h : Window l i s nx ny) (family : Family l i s)
    (left : Completed s (w (base (2*i))) (start l (2*i)) nx)
    (right : Completed s (w (base (2*i+1))) (start l (2*i+1)) ny) : RawCursor s nx ny := by
  have := family.kids
  obtain ⟨step,cur⟩ := frame_cursor (a := l) (by omega) family.frame
  intro ne
  obtain ⟨k,r,addr,len⟩ := h.suffix (cur.symm ▸ ne)
  refine ⟨k,r,?_,by rw [← step];exact len⟩
  rw [← cur,addr,(JoinPick.sides s).2,family.ptr,next_frame,← step]
  split <;> simp only [left.base,right.base]

#print axioms window_start
#print axioms Window.raw
end
end Alias29.U2752.JoinSweep.Physical
