import Uniform2752JoinRowFamily

/-! A missed row advances one step. A hit names two delivered slots
and leaves the cursor parked just after the selected partner. -/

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

open JoinPick (RawSlot RawHave)
open Uniform2752.JoinPartner (width)

theorem to_point {x : Word} (h : RawSlot (start l i) (delivered s l i) x) :
    Point l (delivered s l) i x := by
  obtain ⟨k,lt,eq⟩ := h
  exact ⟨k,lt,by rw [← eq];simp [w]⟩

structure Found (l : Layer) (i : Nat) (t : MachineState) : Prop where
  pc : t.pc = loc (seekPC l) (LowerSeek.matchedIndex (seekPC l))
  frame : t.getReg .x4 = w (base i)
  left : Point l (delivered t l) (2*i) (t.getReg .x17)
  right : Point l (delivered t l) (2*i+1) (t.getReg .x18)

def ReadRow (l : Layer) (i : Nat) (s t : MachineState) :=
  (AtSeek t l i ∧ stepAt t i = stepAt s i+1) ∨ Found l i t

theorem Family.scan (f : Family l i s) (q : Hash) (h : State l s) (mode : Lazy l s)
    (seen : Seen s l i (stepAt s i+1))
    (r : RawHave (seekPC l) s (delivered s l (2*i)) (delivered s l (2*i+1))) :
    ∃ t, Path l q i s t 0 ∧ delivered t l i = delivered s l i ∧ ReadRow l i s t := by
  have lo := f.lo
  have kids := f.kids
  have hi : i < count l := by omega
  obtain ⟨t,n,path,res⟩ := f.execute h mode seen r
  rcases res with ⟨miss,change⟩ | ⟨k,_,len,hit,change,left,right⟩
  · have reg := change.frame.trans f.frame
    obtain ⟨a,c⟩ := frame_cursor hi reg
    have step := a.trans change.step
    have off := c.trans change.cur
    have edit := h.edit hi f.frame change
      (by rw [drawsAt,off,step,if_pos rfl,Nat.add_zero];exact seen) (fun ne => (ne off).elim)
    exact ⟨t,edit.path hi (.steps path),edit.same i hi,.inl ⟨⟨miss,reg⟩,step⟩⟩
  · have reg := change.frame.trans f.frame
    obtain ⟨a,c⟩ := frame_cursor hi reg
    have step := a.trans change.step
    have pos := c.trans change.cur
    have low : 0xc0000 ≤ start l (2*i) := (list_span (by omega : 2*i ≤ count l)).1
    have high : 0xc0000 ≤ start l (2*i+1) := (list_span kids.le).1
    have on : cursorAt t i ≠ 0 := by rw [pos];split <;> omega
    have park : parked l t i := by
      intro _
      rw [step,pos]
      refine ⟨k,?_,rfl⟩
      unfold width at len
      split at len <;> split at len <;> omega
    have edit := h.edit hi f.frame change
      (by rw [drawsAt,step,if_neg on];exact seen) park
    rw [← edit.same _ (by omega : 2*i < count l)] at left
    rw [← edit.same _ kids] at right
    exact ⟨t,edit.path hi (.steps path),edit.same i hi,
      .inr ⟨hit,reg,to_point left,to_point right⟩⟩

#print axioms Family.scan
end
end Alias29.U2752.JoinSweep.Physical
