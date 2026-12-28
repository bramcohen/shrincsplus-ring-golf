import Uniform2752JoinRawRow
import Uniform2752JoinPick

/-! Recover bounded physical indices from an actual partner scan. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse Uniform2752.JoinPartner
open JoinRecover (Child PairAt)
open TopSeek
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {s t : MachineState} {nx ny k n a i u v : Nat}

def RawSlot (d len : Nat) (x : Word) := ∃ k < len, x.toNat = d+32*k

theorem raw_selected (h : JoinRange.Fields s nx ny a)
    (dx : (startAt s .x9).toNat = if a%2 = 0 then u else v)
    (py : (startAt s .x8).toNat = if a%2 = 0 then v else u)
    (start : (s.getReg .x16).toNat = (startAt s .x8).toNat + 32*k)
    (suffix : k+n = width nx ny a) (hi : i < n)
    (x : t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else current s))
    (y : t.getReg .x18 = (if s.getReg .x14 != 0 then current s else slot s i)) :
    RawSlot u nx (t.getReg .x17) ∧ RawSlot v ny (t.getReg .x18) := by
  have prev : (slot s i).toNat = (startAt s .x8).toNat + 32*(k+i) := by
    have room := h.psize
    rw [Uniform2752.JoinBounds.width_eq] at suffix
    split at suffix
    · simp only [slot,BitVec.toNat_add,BitVec.toNat_ofNat,start]
      omega
    · omega
  have curr := h.draw
  rw [dx] at curr
  rw [py] at prev
  have side := h.parity
  rw [x,y]
  by_cases even : a%2 = 0
  · rw [width,if_pos even] at suffix
    split at suffix <;> try omega
    have zero : s.getReg .x14 = 0 := BitVec.eq_of_toNat_eq (side.trans even)
    rw [if_pos even] at curr prev
    simp only [zero,bne_self_eq_false,Bool.false_eq_true,if_false]
    exact ⟨⟨a/2,by omega,curr⟩,k+i,by omega,prev⟩
  · rw [width,if_neg even] at suffix
    split at suffix <;> try omega
    have one : (s.getReg .x14 != 0) = true := by
      apply bne_iff_ne.mpr
      intro e
      rw [e] at side
      exact even side.symm
    rw [if_neg even] at curr prev
    simp only [one,if_true]
    exact ⟨⟨k+i,by omega,prev⟩,a/2,by omega,curr⟩

#print axioms raw_selected
end Alias29.U2752.JoinPick
