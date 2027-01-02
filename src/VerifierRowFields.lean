import VerifierRowSetup

/-! Bridge the sibling setup to the forward row and the unpacked
fixed fields. Slots count from zero. The guard occupies slot zero,
so row i uses output slot i+1 and wire field i+2. -/
namespace Alias29.U2752.Verifier.RingSibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run slot slot_nat)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000

open Forward (item packed fields bits reduce next ownIndex digitAt)

private theorem read (old x y b : Word) (cap d : BitVec 8) :
    let w := packed old x y b cap d
    column w = y.truncate 16 ∧ direction w = b.truncate 8 ∧ digit w = d.toNat := by
  dsimp only
  refine ⟨?_,?_,congrArg BitVec.toNat ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp [column,packed,fields,extractHalfword,replaceHalfword,replaceByte]
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [direction,extractByte_getLsbD]
    interval_cases j <;> simp [packed,fields,replaceByte]
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [extractByte_getLsbD]
    interval_cases j <;> simp [packed,replaceByte]

/-- In the forward record only the sibling halfword, direction byte
and digit byte affect this part of the row. -/
theorem metadata (s : MachineState) (i : Nat) :
    column (item s i) =
      (reduce (next (ownIndex s i) (bits s i) ^^^ 1)).truncate 16 ∧
    direction (item s i) = (bits s i &&& 1).truncate 8 ∧
    digit (item s i) = (s.getByte (digitAt i)).toNat := by
  rw [item]
  exact read _ _ _ _ _ _

def ofField (v : Nat) : Label :=
  ⟨BitVec.ofNat 64 v, BitVec.ofNat 64 (v / 2^64), BitVec.ofNat 64 (v / 2^128)⟩

theorem mark_of_record {s : MachineState} {i v : Nat}
    (a : Combine.record s (Combine.slot 0x2000 (i+1)) = v) : mark s i = ofField v := by
  obtain ⟨lo,mid,hi⟩ := Combine.readback a
  have h : (v / 2^128) < 2^64 := by rw [← hi]; exact BitVec.isLt _
  unfold mark ofField
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat]
  · exact lo
  · exact mid
  · rw [Nat.mod_eq_of_lt h]
    exact hi

end Alias29.U2752.Verifier.RingSibling
