import Uniform2752JoinRawGeometry
import Uniform2752JoinRawSelected
import Uniform2752JoinLazyOpen

/-! Read a physical row in either a root or an internal frame. The
saved cursor is always within the physical partner range. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinPartner (entry)
open JoinRecover (Child PairAt)
open JoinLoop (fieldNat Updated)
open TopSeek (field loc draw other)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000


open Uniform2752.JoinPartner (width)
open TopSeek (startAt)
variable {s t : MachineState} {b : Word} {nx ny u v : Nat}

structure RawHave (b : Word) (s : MachineState) (nx ny : Nat) : Prop where
  pc : s.pc = loc b 24
  drawn : s.getReg .x9 = draw s
  sibling : s.getReg .x8 = other s
  step : (s.getReg .x13).toNat = fieldNat s 0
  bit : s.getReg .x14 = TopSeek.side (s.getReg .x13)
  pending : ∃ k n, (s.getReg .x16).toNat = (startAt s .x8).toNat + 32*k ∧
    k+n = width nx ny (fieldNat s 0)

def RawExit (b : Word) (s t : MachineState) (u v nx ny a : Nat) :=
  (t.pc = b ∧ Updated s t (a+1) 0) ∨
  ∃ k, 0 < k ∧ k ≤ width nx ny a ∧ t.pc = loc b (LowerSeek.matchedIndex b) ∧
    Updated s t a ((if a%2 = 0 then v else u)+32*k) ∧
    RawSlot u nx (t.getReg .x17) ∧ RawSlot v ny (t.getReg .x18)

theorem RawHave.execute (h : RawHave b s nx ny)
    (site : LowerSeek.Site b) (span : TopSeek.Span (s.getReg .x4) 64)
    (mode : s.getReg .x7 = 0)
    (left : RawList s (field s 16) u nx ((fieldNat s 0+2)/2))
    (right : RawList s (field s 16+64) v ny ((fieldNat s 0+1)/2)) :
    ∃ t c, Steps Signer.image s c c t ∧ RawExit b s t u v nx ny (fieldNat s 0) := by
  have hl := left.size
  have hr := right.size
  have high := left.high
  have fit : fieldNat s 0 + 1 < 2^32 := by omega
  obtain ⟨geo,dx,py⟩ := raw_geometry left right mode (by omega)
  have keep : TopSeek.Kept s s := ⟨fun _ _ => rfl,rfl⟩
  have fields := geo.fields keep h.drawn h.sibling h.step h.bit
  have drawEq : (startAt s .x9).toNat = if fieldNat s 0%2 = 0 then u else v := by
    rw [startAt,h.drawn];exact dx
  have base : (startAt s .x8).toNat = if fieldNat s 0%2 = 0 then v else u := by
    rw [startAt,h.sibling];exact py
  obtain ⟨k,n,addr,len⟩ := h.pending
  obtain ⟨t,c,path,_,res⟩ := JoinLoop.run_raw site h.pc span
    (by rw [h.sibling];exact geo.partner) (by rw [h.drawn];exact geo.draw)
    fields rfl fit addr len (by unfold Uniform2752.JoinBounds.draws;split <;> omega)
  refine ⟨t,c,path,?_⟩
  rcases res with skip | ⟨i,lt,pc,w,x,y⟩
  · exact .inl skip
  · rw [base] at w
    exact .inr ⟨k+i+1,by omega,by omega,pc,w,raw_selected fields drawEq base addr len lt x y⟩

#print axioms RawHave.execute
end
end Alias29.U2752.JoinPick
