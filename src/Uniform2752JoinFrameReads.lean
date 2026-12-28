import Uniform2752JoinAllocation
import SignLowerStartup

/-! Convert the installer’s 32-bit reads to natural offsets. Each
buffer, stop and slot address is below the end of its allocation. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

variable {l : Layer} {s : MachineState} {j : Nat}

theorem read_at (s : MachineState) (j n : Nat) :
    read s (base j+n) = (s.getWord32 (addr j + w n)).toNat := by
  rw [TopBatch.read,addr,show w (base j)+w n = w (base j+n) from bv_ofNat_add _ _]

structure EmptyList (l : Layer) (j : Nat) (s : MachineState) : Prop where
  first : read s (base j) = start l j
  last : read s (base j+4) = start l j
  limit : read s (base j+8) = start l j+32*capacity l j
  step : read s (base j+24) = 0
  cur : read s (base j+28) = 0
  out : read s (base j+48) = buffer l j
  used : read s (base j+52) = buffer l j
  stop : read s (base j+56) = buffer l j+4*capacity l j

theorem empty_list (h : Fields l j s) (hi : j < count l) : EmptyList l j s := by
  have extent := room hi
  unfold buffer start at extent
  have read32 (n : Nat) (x : Word) (eq : s.getWord32 (addr j + w n) = x.truncate 32)
      (fit : x.toNat < 2^32) : read s (base j+n) = x.toNat := by
    rw [read_at,eq,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,Nat.mod_eq_of_lt fit]
  have lim : (LowerFrames.limit l j (lists l j)).toNat = start l j+32*capacity l j := by
    rw [LowerFrames.limit,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      small (by omega),start]
    omega
  have out : (LowerFrames.output l j (lists l j)).toNat = buffer l j := by
    rw [LowerFrames.output,BitVec.toNat_add,lim,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      small (by omega),buffer]
    unfold start
    omega
  have stop : (LowerFrames.stop l j (lists l j)).toNat = buffer l j+4*capacity l j := by
    rw [LowerFrames.stop,BitVec.toNat_add,out,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      small (by omega)]
    unfold buffer start
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact read32 0 _ h.start (by omega)
  · exact read32 4 _ h.finish (by omega)
  · exact (read32 8 _ h.limit (by rw [lim,start];omega)).trans lim
  · rw [read_at];exact congrArg BitVec.toNat h.step
  · rw [read_at];exact congrArg BitVec.toNat h.cur
  · exact (read32 48 _ h.out (by rw [out,buffer,start];omega)).trans out
  · exact (read32 52 _ h.used (by rw [out,buffer,start];omega)).trans out
  · exact (read32 56 _ h.stop (by rw [stop,buffer,start];omega)).trans stop

#print axioms empty_list
end
end Alias29.U2752.JoinSweep
