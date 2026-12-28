import Uniform2752JoinPointers
import HT3MatchedSeek2752

/-! Convert the single STEP/CUR update into the memory facts used by
the HASH handler. No child array or parent modulus is overwritten. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (Value)
open TopHash (Ports parent start slot)
open HT3.Matched (Table)
open TopSeek (stateAddr)
open JoinLoop (Updated)
open JoinRecover (Child)
open JoinBand (Band)
open TopBatch (w)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {s t : MachineState} {a cur m n d : Nat} {c : Child}

def Beyond (s : MachineState) (a : Nat) := (s.getReg .x4).toNat+64 ≤ a

theorem band (u : Updated s t a cur) (lo : Beyond s d) :
    Band s t d (2^24) := by
  intro z low high valid
  unfold Beyond at lo
  have pos : (stateAddr s).toNat = (s.getReg .x4).toNat+24 := by
    rw [stateAddr,BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat+24 < 2^64;omega)]
    rfl
  have align : (alignToDword (w z)).toNat ≥ d-7 := by
    rw [alignToDword_toNat,TopBatch.small (by omega)]
    omega
  have ne : alignToDword (w z) ≠ stateAddr s := by intro eq;rw [eq] at align;omega
  rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,u.keep _ ne]

theorem Delivered.move (h : Delivered s c n) (u : Updated s t a cur) (lo : Beyond s c.start) :
    Delivered t c n := by
  refine ⟨h.low,h.high,h.aligned,?_⟩
  intro i hi seen
  have := h.high
  have word := (band u lo).part le_rfl h.aligned (i := i) (by omega)
  have zero := word 0#64 (by decide) (by decide)
  rw [BitVec.add_zero] at zero
  rw [JoinWrite.At,zero,word 8 (by decide) (by decide)]
  exact h.cells i hi seen

structure Ready (s : MachineState) (n m d : Nat) (head tree : Word) : Prop where
  table : Table s n m
  ports : Ports s
  ne : s.getReg .x4 ≠ s.getReg .x6
  distinct : parent s + 8 ≠ stateAddr s
  base : start s = w d
  endEq : slot s = w (d+32*n)
  header : TopHash.header s = head
  word : s.getMem 0x2008 = tree

variable {head tree : Word}

theorem Ready.move (h : Ready s n m d head tree) (u : Updated s t a cur) :
    Ready t n m d head tree := by
  have save : TopSeek.Write s t (t.getMem (stateAddr s)) := ⟨u.regs,u.frame,rfl,u.keep⟩
  have diff (off : Word) (ne : off ≠ 24) : s.getReg .x4 + off ≠ stateAddr s :=
    fun eq => ne ((BitVec.add_right_inj _).mp eq)
  have addr : s.getReg .x4 ≠ stateAddr s := by simpa using diff 0 (by decide)
  have ph : parent t = parent s := by rw [parent,parent,u.frame,u.keep _ (diff _ (by decide))]
  have lo := h.table.space.nodeFrame.lo
  have hi := h.table.space.nodeFrame.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  have pos : (stateAddr s).toNat = (s.getReg .x4).toNat+24 := by
    rw [stateAddr,BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat+24 < 2^64;omega)]
    rfl
  have sep : (0x2008 : Word) ≠ stateAddr s := by
    intro eq
    rw [← eq] at pos
    change 0x2008 = _ at pos
    omega
  have p := h.ports
  refine ⟨h.table.moved save h.distinct,
    ⟨(u.regs _ (by decide)).trans p.mode,(u.regs _ (by decide)).trans p.src,
      (u.regs _ (by decide)).trans p.bytes,(u.regs _ (by decide)).trans p.dst,
      (u.regs _ (by decide)).trans p.radix⟩,?_,?_,?_,?_,?_,(u.keep _ sep).trans h.word⟩
  · rw [u.frame,u.regs .x6 (by decide)];exact h.ne
  · rw [ph,stateAddr,u.frame];exact h.distinct
  · rw [start,u.frame,u.keep _ addr];exact h.base
  · rw [slot,u.frame,u.keep _ addr];exact h.endEq
  · rw [TopHash.header,u.frame,u.keep _ (diff _ (by decide))];exact h.header

#print axioms Ready.move
#print axioms Delivered.move
end Alias29.U2752.JoinPick
