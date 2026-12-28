import Uniform2752JoinDone

/-! Bounds and fixed fields at a lower internal producer. No writable
slot is required at a full list. The upper bound is the limit word
tested by seek, even after a return from a nested comparison. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open TopHash (start slot parent modulus Ports Span)
open TopSeek (stateAddr field)
open TopBatch (w small)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

structure Control (s : MachineState) (d cap k : Nat) (head tree : Word) (flag : Word := 1) : Prop where
  frame : Span (s.getReg .x4) 64
  par : Span (parent s) 64
  early : (parent s).toNat+64 ≤ (s.getReg .x4).toNat
  before : (s.getReg .x4).toNat+64 ≤ d
  aligned : d%8 = 0
  space : d+32*cap ≤ 2^24
  startEq : start s = w d
  limit : (field s 8).toNat = d+32*cap
  ports : Ports s
  mode : s.getReg .x7 = flag
  ne : s.getReg .x4 ≠ s.getReg .x6
  internal : TopSeek.tip s = false
  fit : Fits k
  modEq : modulus s = divisor k
  hd : TopHash.header s = head
  word : s.getMem 0x2008 = tree

variable {s t : MachineState} {d cap k n : Nat} {head tree flag : Word}

theorem Control.mark (h : Control s d cap k head tree flag) :
    (stateAddr s).toNat = (s.getReg .x4).toNat+24 := by
  have := h.before
  have := h.space
  rw [stateAddr,BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat+24 < 2^64;omega)]
  rfl

theorem Control.separate (h : Control s d cap k head tree flag) :
    (parent s+8).toNat < (s.getReg .x4).toNat := by
  have := h.early
  have := (s.getReg .x4).isLt
  rw [BitVec.toNat_add_of_lt (by change (parent s).toNat+8 < 2^64;omega)]
  change (parent s).toNat+8 < _
  omega

theorem Control.meta (h : Control s d cap k head tree flag) (keep : Stable s t d cap)
    (off : Word) (lo : 0 < off.toNat) (hi : off.toNat < 64) (ne : off ≠ 24) :
    t.getMem (s.getReg .x4+off) = s.getMem (s.getReg .x4+off) := by
  have := h.frame.lo
  have := h.before
  have := h.space
  have pos : (s.getReg .x4+off).toNat = (s.getReg .x4).toNat+off.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  exact keep.keep _ (.inr (by omega)) (by intro e;have := congrArg BitVec.toNat e;omega)
    (fun e => ne ((BitVec.add_right_inj _).mp e)) (.inl (by omega))

theorem Control.children (h : Control s d cap k head tree flag) (keep : Stable s t d cap) :
    field t 16 = field s 16 := by
  change (extractWord32 (t.getMem (t.getReg .x4 + 16)) 0).zeroExtend 64 =
    (extractWord32 (s.getMem (s.getReg .x4 + 16)) 0).zeroExtend 64
  rw [keep.frame,h.meta keep 16 (by decide) (by decide) (by decide)]

theorem Control.move (h : Control s d cap k head tree flag) (keep : Stable s t d cap) :
    Control t d cap k head tree flag := by
  have par : parent t = parent s := by
    rw [parent,parent,keep.frame,h.meta keep 16 (by decide) (by decide) (by decide)]
  have lim : field t 8 = field s 8 := by
    change (extractWord32 (t.getMem (t.getReg .x4 + 8)) 0).zeroExtend 64 =
      (extractWord32 (s.getMem (s.getReg .x4 + 8)) 0).zeroExtend 64
    rw [keep.frame,h.meta keep 8 (by decide) (by decide) (by decide)]
  have wordEq : t.getMem (parent s+8) = s.getMem (parent s+8) := by
    have := h.separate
    have := h.mark
    have := h.before
    have := h.par.lo
    have pos : (parent s+8).toNat = (parent s).toNat+8 := by
      have := h.early
      have := (s.getReg .x4).isLt
      rw [BitVec.toNat_add_of_lt (by change (parent s).toNat+8 < 2^64;omega)]
      rfl
    exact keep.keep _ (.inr (by omega)) (by intro e;have := congrArg BitVec.toNat e;omega)
      (by intro e;have := congrArg BitVec.toNat e;omega) (.inl (by omega))
  have r := keep.regs
  have p := h.ports
  refine ⟨by rw [keep.frame];exact h.frame,by rw [par];exact h.par,
    by rw [par,keep.frame];exact h.early,by rw [keep.frame];exact h.before,
    h.aligned,h.space,keep.base.trans h.startEq,by rw [lim,h.limit],
    ⟨(r _ (by decide)).trans p.mode,(r _ (by decide)).trans p.src,
      (r _ (by decide)).trans p.bytes,(r _ (by decide)).trans p.dst,
      (r _ (by decide)).trans p.radix⟩,(r _ (by decide)).trans h.mode,?_,?_,h.fit,?_,?_,
    keep.tree.trans h.word⟩
  · rw [keep.frame,r .x6 (by decide)];exact h.ne
  · rw [TopSeek.tip,h.children keep];exact h.internal
  · rw [modulus,par,wordEq];exact h.modEq
  · rw [TopHash.header,keep.frame,h.meta keep 32 (by decide) (by decide) (by decide)]
    exact h.hd

theorem Control.stop (h : Control s d cap k head tree flag) (pos : (slot s).toNat = d+32*n)
    (le : n ≤ cap) : TopSeek.full s = true ↔ n = cap := by
  have eq : field s 4 = slot s := by
    change (extractWord32 (s.getMem (s.getReg .x4 + 0#64)) 1).zeroExtend 64 = _
    rw [BitVec.add_zero];rfl
  rw [TopSeek.full,eq,BitVec.ult,h.limit,pos,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

theorem Control.ready (h : Control s d cap k head tree flag) (pos : (slot s).toNat = d+32*n)
    (room : n < cap) : Ready s n k d head tree := by
  have low := h.frame.lo
  have early := h.early
  have before := h.before
  have upper := h.space
  have align := h.aligned
  have base : (start s).toNat = d := by rw [h.startEq,small (by omega)]
  have table : HT3.Matched.Table s n k :=
    ⟨⟨h.frame,h.par,⟨by omega,by change (slot s).toNat+32 ≤ 2^24;omega,by omega⟩,
      by omega,by omega⟩,by omega,by omega,by omega,h.fit,h.modEq⟩
  refine ⟨table,h.ports,h.ne,?_,h.startEq,BitVec.eq_of_toNat_eq ?_,h.hd,h.word⟩
  · have := h.separate
    have := h.mark
    intro e
    have bad := congrArg BitVec.toNat e
    omega
  · rw [pos,small (by omega)]

#print axioms Control.move
#print axioms Control.ready
end Alias29.U2752.JoinPick
