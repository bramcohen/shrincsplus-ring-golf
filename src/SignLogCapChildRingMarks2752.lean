import SignLogCapChildRingRecords2752
import SignLogRingTwinMarks2752

/-! See docs/reduction/SignLogCapChildRingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

variable {s t u v : MachineState} {i j k d n b : Nat}

open Twin (Marked painted)
variable {tag : Word}

theorem apart (hi : i < 47) (hj : j < 47) (ne : i ≠ j) {x y : Word}
    (hx : x.toNat ≤ 16) (hy : y.toNat ≤ 16) : dest i+x ≠ dest j+y := by
  intro eq
  have e := congrArg BitVec.toNat eq
  rw [lane hi hx,lane hj hy] at e
  omega

theorem hit (mark : Twin.Marked s t (dest j) tag) (yes : s.getReg .x28 = tag)
    (bound : Fits s (radix j)) : Stored t j := by
  have ne (x y : Word) (diff : x ≠ y) : dest j+x ≠ dest j+y :=
    fun e => diff (add_left_cancel e)
  have z := mark.memory (dest j+0)
  have m := mark.memory (dest j+8)
  have h := mark.memory (dest j+16)
  rw [if_pos yes,painted,if_neg (ne 0 16 (by decide)),if_neg (ne 0 8 (by decide)),if_pos rfl,
    add_zero] at z
  rw [if_pos yes,painted,if_neg (ne 8 16 (by decide)),if_pos rfl] at m
  rw [if_pos yes,painted,if_pos rfl] at h
  unfold Stored
  rw [h,m,z]
  exact bound

theorem kept (mark : Twin.Marked s t (dest j) tag) (hj : j < 47)
    (bound : s.getReg .x28 = tag → Fits s (radix j)) : Preserved s t := by
  intro i hi old
  by_cases yes : s.getReg .x28 = tag
  · by_cases eq : i = j
    · subst i
      exact hit mark yes (bound yes)
    · apply old.move hi
      intro x hx
      rw [mark.memory,if_pos yes,painted,if_neg (apart (y := 16) hi hj eq hx (by decide)),
        if_neg (apart (y := 8) hi hj eq hx (by decide)),if_neg (apart (y := 0) hi hj eq hx (by decide))]
  · exact old.move hi fun x _ => (mark.memory _).trans (if_neg yes)

end Alias29.U2752.Signer.Scan.RingRows.RecordBound
