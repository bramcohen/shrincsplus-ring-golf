import SignLogCapLowerSpatial2752
import SignLogHeadLayout2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count w)
open LogHeads (shifted)
open LogHeads.Append (Bank)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {l : Layer} {s t : MachineState} {j k n : ℕ} {p : Word}

abbrev head (l : Layer) (j : ℕ) := shifted (heads l j)

theorem wide (l : Layer) (a : j = 2 ∨ j = 3) :
    j < count l ∧ 13 ≤ capacity l j := by
  rcases a with rfl|rfl <;> cases l <;> decide +kernel

theorem head_num (hi : j < count l) (i : Fin 128) :
    (head l j i).toNat = (lists l j).toNat + 32*capacity l j + 4*i.val := by
  have := past hi
  simp only [head,shifted,heads,limit,w,BitVec.toNat_add,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega

theorem head_span (a : j = 2 ∨ j = 3) (i : Fin 128) :
    0xc0000 ≤ (head l j i).toNat ∧
    (head l j i).toNat + 4 ≤ (lists l (j+1)).toNat := by
  obtain ⟨hi,cap⟩ := wide l a
  have lo := (list_span hi.le).1
  rw [head_num hi,list_step hi]
  omega

theorem Room.apart (r : Room l k p) (hi : k < count l) (a : j = 2 ∨ j = 3)
    (i : Fin 128) : head l j i ≠ p+28 := by
  obtain ⟨bound,_⟩ := wide l a
  intro eq
  have same := congrArg BitVec.toNat eq
  rw [r.link hi] at same
  rcases lt_trichotomy k j with lt|rfl|gt
  · have pastK := monotone (show k+1 ≤ j from lt) bound.le
    rw [list_step hi] at pastK
    rw [head_num bound] at same
    have := r.hi
    omega
  · rw [head_num hi] at same
    have := r.hi
    omega
  · have before := monotone (show j+1 ≤ k from gt) hi.le
    have endAt := (head_span (l := l) a i).2
    have := r.lo
    omega

theorem banks (idx : Indexed l s t) (a : j = 2 ∨ j = 3) :
    Bank t (head l j) (live l j 0) (fun _ => []) (head l j) := by
  obtain ⟨v,_,c⟩ := idx.cleared
  apply LogHeads.emptyBank
  · apply LogHeads.valid <;> rcases a with rfl|rfl <;> cases l <;> decide +kernel
  intro i hi
  apply c.zero i hi
  rcases a with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl

#print axioms head_span
#print axioms Room.apart
#print axioms banks
end Alias29.U2752.LogHeap.Meter
