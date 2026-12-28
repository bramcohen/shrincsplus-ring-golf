import Uniform2752JoinAvailable

/-! At have in mode zero, either advance the suspended draw or return
exactly one new output to the caller with a nonzero saved cursor. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (header)
open Uniform2752.JoinClean (pack)
open Uniform2752.JoinReuse (Pair)
open JoinLoop (fieldNat)
open TopSeek (field loc draw other side)
open TopBatch (w)
open Signer.Scan.RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 19000

variable {q : Hash}

structure LazyRow (z : Job q) (s : MachineState) : Prop where
  ctl : Control s z.d z.cap z.k (w (header (z.tree.producer z.index) (pack 0 0)))
    (z.tree.producer z.index).tree 0
  left : Available s (field s 16) z.l z.m ((fieldNat s 0+2)/2)
  right : Available s (field s 16+64) z.r z.m ((fieldNat s 0+1)/2)
  lo : Beyond s z.l.start
  hi : Beyond s z.r.start
  drawn : s.getReg .x9 = draw s
  otherReg : s.getReg .x8 = other s
  step : (s.getReg .x13).toNat = fieldNat s 0
  parity : s.getReg .x14 = side (s.getReg .x13)

variable {z : Job q} {s : MachineState} {b : Word} {out : List Pair}

theorem LazyRow.run (h : LazyRow z s) (site : LowerSeek.Site b) (pc : s.pc = loc b 24)
    (state : z.atSeek s out) (room : out.length < z.cap)
    (atRow : JoinContinue.AtRow s (test z.l z.r z.m) z.l.first.length z.r.first.length
      z.cap (fieldNat s 0) out) :
    ∃ t blocks xs, Run q s t blocks ∧ Stable s t z.d z.cap ∧ z.atSeek t xs ∧
      xs.length = out.length+blocks ∧
      ((blocks = 0 ∧ t.pc = b ∧ fieldNat t 0 = fieldNat s 0+1 ∧ fieldNat t 1 = 0) ∨
       (blocks = 1 ∧ t.pc = loc b 18 ∧ fieldNat t 0 = fieldNat s 0 ∧ fieldNat t 1 ≠ 0)) := by
  have c := h.ctl
  have := state.bounds.2
  have := h.left.data.high
  have := h.right.data.high
  have fit : fieldNat s 0+1 < 2^32 := by omega
  obtain ⟨geo,dx,py⟩ := lazy_geometry h.left h.right c.mode (by omega)
  have keep : TopSeek.Kept s s := ⟨fun _ _ => rfl,rfl⟩
  have fields := geo.fields keep h.drawn h.otherReg h.step h.parity
  have row := served_row h.left.data h.right.data fields
    (by rw [TopSeek.startAt,h.drawn];exact dx) (by rw [TopSeek.startAt,h.otherReg];exact py)
  have span : TopSeek.Span (s.getReg .x4) 64 := ⟨c.frame.align,c.frame.hi⟩
  obtain ⟨t,k,path,res⟩ := row.execute q z.prep site pc span
    (by rw [h.otherReg];exact geo.partner) (by rw [h.drawn];exact geo.draw) rfl fit
    atRow room z.inner (c.ready state.count room) h.left.data.delivered h.right.data.delivered
    h.lo h.hi c.before c.aligned c.space state.data z.clean
  obtain ⟨xs,st,live,len,exit⟩ := row_progress state res c.frame.lo span c.before room row.other
  refine ⟨t,k,xs,path,st,live,len,?_⟩
  rcases exit with miss | ⟨one,step,saved,back,_⟩
  · exact .inl miss
  · exact .inr ⟨one,back c.mode,step,saved⟩

#print axioms LazyRow.run
end
end Alias29.U2752.JoinPick
