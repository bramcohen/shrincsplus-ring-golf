import Uniform2752JoinRowAsk

/-! At seek, a live row resumes in place. Otherwise read the child
selected by the parity of STEP and return to the saved row. -/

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

def Enabled (s : MachineState) :=
  TopSeek.root s = true ∨ (TopSeek.full s = false ∧ TopSeek.tip s = false)

theorem Family.beginRow (f : Family l i s) (st : State l s) (mode : Lazy l s)
    (children : Children l q i) (pc : s.pc = seekPC l) (go : Enabled s) :
    Opened l q i s := by
  have lo := f.lo
  have high := f.kids
  have := count_le l
  obtain ⟨step,cur⟩ := frame_cursor (a := l) (by omega) f.frame
  obtain ⟨t,n,path,keep,result⟩ := JoinPick.raw_open (LowerFrames.site l) pc
    (by rw [f.frame];exact heap_span (by omega)) go
    (by rw [TopSeek.batch,mode.mode];decide) (f.cursor st)
  rcases result with ⟨off,here,draw⟩ | ⟨on,frame,row⟩
  · exact f.ask st mode children (cur.trans off) path keep
      ⟨here,draw.trans (pick_frames f.ptr step.symm).1⟩
  have move : Path l q i s t 0 := .quiet st path keep
  have seen := st.cursors.seen i lo high
  rw [drawsAt,cur,if_neg on] at seen
  have mem := TopBatch.read_congr keep.mem
  have same (j : Nat) : delivered t l j = delivered s l j := by rw [delivered,delivered,mem]
  have eq : stepAt t i = stepAt s i := mem _
  refine ⟨t,0,move,.inr ⟨⟨lo,high,frame.trans f.frame,(mem _).trans f.left⟩,same i,eq,?_,?_⟩⟩
  · rw [Seen,eq,same,same];exact seen
  · rw [same,same];exact row

theorem Family.advance (f : Family l i s) (st : State l s) (mode : Lazy l s)
    (children : Children l q i) (pc : s.pc = seekPC l) (go : Enabled s) :
    ∃ t n, Path l q i s t n ∧
      (AtFull t l ∨ Retry l i s t ∨ (Found l i t ∧ delivered t l i = delivered s l i)) := by
  obtain ⟨t,n,path,full|ready⟩ := f.beginRow st mode children pc go
  · exact ⟨t,n,path,.inl full⟩
  obtain ⟨u,run,len,res⟩ := ready.family.scan q path.state (mode.later path.regs)
    ready.seen ready.row
  refine ⟨u,_,path.trans run,.inr ?_⟩
  rcases res with ⟨next,step⟩ | found
  · exact .inl ⟨next,len.trans ready.same,by rw [step,ready.step]⟩
  · exact .inr ⟨found,len.trans ready.same⟩

#print axioms Family.advance
end
end Alias29.U2752.JoinSweep.Physical
