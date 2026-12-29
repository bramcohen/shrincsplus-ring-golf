import Uniform2752JoinRowPath
import Uniform2752JoinRawOpen
import Uniform2752JoinRawReturn

/-! Connect the live physical list lengths to the low-level row reader. -/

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

open JoinPick (RawList RawHave RawCursor)
open TopSeek (field)
open Uniform2752.JoinPartner (width)

theorem RowFrame.raw (r : RowFrame l i s) (hi : i < count l) (nle : n ≤ delivered s l i) :
    RawList s (w (base i)) (start l i) (delivered s l i) n := by
  have := count_le l
  have lim := room hi
  unfold buffer at lim
  have size := r.size
  have span := heap_span (j := i) (by omega)
  refine ⟨span,?_,nle,by omega,start_align hi⟩
  rw [TopSeek.first,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
    ← JoinBand.low s _ span.1,small (by unfold base;omega),r.first]

structure Family (l : Layer) (i : Nat) (s : MachineState) : Prop where
  lo : 1 ≤ i
  kids : 2*i+1 < count l
  frame : s.getReg .x4 = w (base i)
  left : read s (base i+16) = base (2*i)

theorem Family.ptr (f : Family l i s) : field s 16 = w (base (2*i)) := by
  have := count_le l
  have := f.kids
  apply BitVec.eq_of_toNat_eq
  rw [heap_field f.frame (by omega),f.left,small (by unfold base;omega)]

theorem Family.cursor (f : Family l i s) (h : State l s) :
    RawCursor s (delivered s l (2*i)) (delivered s l (2*i+1)) := by
  have lo := f.lo
  have hi := f.kids
  obtain ⟨step,cur⟩ := frame_cursor (a := l) (by omega) f.frame
  intro active
  obtain ⟨k,r,eq,len⟩ := h.cursors.range lo hi (cur.symm ▸ active)
  have pick := (pick_frames f.ptr step.symm).2
  have bound : otherIndex i (stepAt s i) < count l := by unfold otherIndex;omega
  have child := h.rows _ (by unfold otherIndex;omega) bound
  have addr := (child.raw bound (Nat.zero_le _)).base
  refine ⟨k,r,?_,by rw [← step];exact len⟩
  rw [← cur,eq,pick,addr]
  by_cases e : stepAt s i % 2 = 0
  · simp [otherIndex,e]
  · have odd : stepAt s i % 2 = 1 := by omega
    simp [otherIndex,odd]

theorem Family.execute (f : Family l i s) (h : State l s) (mode : Lazy l s)
    (seen : Seen s l i (stepAt s i+1))
    (haveRow : RawHave (seekPC l) s (delivered s l (2*i)) (delivered s l (2*i+1))) :
    ∃ t n, Steps Signer.image s n n t ∧ JoinPick.RawExit (seekPC l) s t
      (start l (2*i)) (start l (2*i+1)) (delivered s l (2*i)) (delivered s l (2*i+1))
      (stepAt s i) := by
  have lo := f.lo
  have hi := f.kids
  have := count_le l
  have step := (frame_cursor (a := l) (by omega) f.frame).1
  rw [step] at seen ⊢
  apply haveRow.execute (LowerFrames.site l) (by rw [f.frame];exact heap_span (by omega)) mode.mode
  · rw [f.ptr]
    exact (h.rows _ (by omega) (by omega)).raw (by omega) (by have := seen.1;omega)
  · rw [f.ptr,next_frame]
    exact (h.rows _ (by omega) hi).raw hi (by have := seen.2;omega)

#print axioms Family.execute
#print axioms Family.cursor
end
end Alias29.U2752.JoinSweep.Physical
