import Uniform2752JoinPick

/-! Decode the two selected pointers from the live row. Parity changes
which pointer is current, while HASH always receives left then right. -/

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

variable {l r : Child} {i k n a m : Nat} {s : MachineState}

theorem Row.partner (h : Row s l r m a)
    (start : (s.getReg .x16).toNat = (startAt s .x8).toNat + 32*k)
    (suffix : k+n = width l.first.length r.first.length a) (hi : i < n) :
    (slot s i).toNat = (startAt s .x8).toNat + 32*(k+i) := by
  have room := h.fields.psize
  rw [Uniform2752.JoinBounds.width_eq] at suffix
  split at suffix
  · simp only [slot,BitVec.toNat_add,BitVec.toNat_ofNat,start]
    omega
  · omega

theorem Row.selected (h : Row s l r m a)
    (start : (s.getReg .x16).toNat = (startAt s .x8).toNat + 32*k)
    (suffix : k+n = width l.first.length r.first.length a) (hi : i < n) :
    (test l r m (entry a (k+i)) = true ↔ label s (current s) = label s (slot s i)) ∧
    PairAt l r (body l r (entry a (k+i)))
      (if s.getReg .x14 != 0 then slot s i else current s)
      (if s.getReg .x14 != 0 then current s else slot s i) := by
  have curr : (current s).toNat = (startAt s .x9).toNat + 32*(a/2) := h.fields.draw
  have prev := h.partner start suffix hi
  rw [h.drawn] at curr
  rw [h.other] at prev
  have side := h.fields.parity
  by_cases even : a%2 = 0
  · rw [width,if_pos even] at suffix
    split at suffix <;> try omega
    have zero : s.getReg .x14 = 0 := BitVec.eq_of_toNat_eq (side.trans even)
    rw [if_pos even] at curr prev
    simp only [entry,if_pos even,zero,bne_self_eq_false,Bool.false_eq_true,if_false]
    exact ⟨checked h.left h.right (by omega) (by omega) (by omega) (by omega) curr prev,
      physical (by omega) (by omega) curr prev⟩
  · rw [width,if_neg even] at suffix
    split at suffix <;> try omega
    have one : (s.getReg .x14 != 0) = true := by
      apply bne_iff_ne.mpr
      intro e
      rw [e] at side
      exact even side.symm
    rw [if_neg even] at curr prev
    simp only [entry,if_neg even,one,if_true]
    exact ⟨(checked h.left h.right (by omega) (by omega) (by omega) (by omega) prev curr).trans
      eq_comm,physical (by omega) (by omega) prev curr⟩

#print axioms Row.selected
end Alias29.U2752.JoinPick
