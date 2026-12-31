import PathLoads2752
import Alias29Reloc

/-! §3.4. Instructions for reading the verifier's salt. Shift amounts
and load addresses depend only on the layout. The two ADDIs use 1024
as a temporary base so every aligned word fits a signed displacement. -/

namespace Alias29.U2752.SaltReader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
set_option autoImplicit false

open RiscvZkvm.Interpreter

private theorem front (x : BitVec 12) (b : BitVec 20) {i n : Nat} (h : i+n ≤ 20) :
    (x ++ b).extractLsb' i n = b.extractLsb' i n := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    if_pos (by omega)]

private theorem back (x : BitVec 12) (b : BitVec 20) :
    immI (x ++ b) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [immI, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, if_neg (by omega)]
  simp [hj]

def extend (x : BitVec 6) : BitVec 12 := 0#6 ++ x

private theorem shamt (x : BitVec 6) (b : BitVec 20) :
    (extend x ++ b).extractLsb' 20 6 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, if_neg (by omega),
    extend, BitVec.getLsbD_append, if_pos (by omega)]
  simp [hj]

private theorem top (x : BitVec 6) (b : BitVec 20) :
    (extend x ++ b).extractLsb' 26 6 = 0#6 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, if_neg (by omega),
    extend, BitVec.getLsbD_append, if_neg (by omega)]
  simp

private theorem fields (x : BitVec 12) (b : BitVec 20) :
    (x ++ b).extractLsb' 0 7 = b.extractLsb' 0 7 ∧
    (x ++ b).extractLsb' 7 5 = b.extractLsb' 7 5 ∧
    (x ++ b).extractLsb' 12 3 = b.extractLsb' 12 3 ∧
    (x ++ b).extractLsb' 15 5 = b.extractLsb' 15 5 :=
  ⟨front _ _ (by decide), front _ _ (by decide), front _ _ (by decide), front _ _ (by decide)⟩

def displacement (j : Nat) := BitVec.ofNat 12 (3152 + 8*j)
def adjust (j : Nat) := displacement j ++ 0x40413#20
def shr (k : Nat) := extend (BitVec.ofNat 6 k) ++ 0xe5e13#20
def shl (k : Nat) := extend (BitVec.ofNat 6 k) ++ 0xe1e13#20
def liftNext (k : Nat) := extend (BitVec.ofNat 6 k) ++ 0xe9e93#20

theorem decode_adjust (j : Nat) :
    decodeInstruction (adjust j) = some (.base (.ADDI .x8 .x8 (displacement j))) := by
  simp only [adjust, decodeInstruction, decode, fields, back]
  rfl

theorem decode_shr (k : Nat) :
    decodeInstruction (shr k) = some (.base (.SRLI .x28 .x28 (BitVec.ofNat 6 k))) := by
  simp only [shr, decodeInstruction, decode, fields, shamt, top]
  rfl

theorem decode_shl (k : Nat) :
    decodeInstruction (shl k) = some (.base (.SLLI .x28 .x28 (BitVec.ofNat 6 k))) := by
  simp only [shl, decodeInstruction, decode, fields, shamt, top]
  rfl

theorem decode_next (k : Nat) :
    decodeInstruction (liftNext k) = some (.base (.SLLI .x29 .x29 (BitVec.ofNat 6 k))) := by
  simp only [liftNext, decodeInstruction, decode, fields, shamt, top]
  rfl

set_option maxRecDepth 4000 in
theorem offset {j : Nat} (hj : j < 344) :
    1024#64 + signExtend12 (displacement j) = addr j := by
  have all : ∀ i : Fin 344, 1024#64 + signExtend12 (displacement i) = addr i := by
    decide +kernel
  exact all ⟨j,hj⟩

end Alias29.U2752.SaltReader

-- rss41002
