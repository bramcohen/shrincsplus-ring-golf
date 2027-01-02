import VerifierGuardCall

/-! Row and lane arithmetic for the verifier's binary ring packet.
The word used by subsequent unary calls never includes the nonce. -/
namespace Alias29.U2752.Verifier.RingPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run atPart)
open OracleComp
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 750000

structure Label where
  lo : Word
  mid : Word
  hi : Word

def node (s : MachineState) : Label := ⟨s.getReg .x13,s.getReg .x14,s.getReg .x15⟩
def peer (s : MachineState) : Label := ⟨s.getReg .x16,s.getReg .x17,s.getReg .x18⟩

def row (s : MachineState) (i : Nat) := s.getMem (Forward.slot i)
def column (w : Word) := extractHalfword w 0
def cap (w : Word) := (extractByte w 5).toNat
def base (i : Nat) (w : Word) :=
  (BitVec.ofNat 64 i <<< (26 : Nat)) + ((column w).zeroExtend 64 <<< (14 : Nat)) + 256#64

def lane (i : Nat) (w : Word) := base i w + BitVec.ofNat 64 (256 * cap w)
def serial (s : MachineState) (i : Nat) :=
  let plain := lane i (row s i)
  if i = 1 then plain ||| s.getReg .x30 else plain

def extra (i : Nat) : Nat := if i = 1 then 1 else 0

variable {s t : MachineState} {i : Nat}

theorem base_nat (hi : i < 45) (w : Word) :
    (base i w).toNat = i*2^26 + (column w).toNat*2^14 + 256 := by
  have := (column w).isLt
  simp only [base,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
    BitVec.zeroExtend,BitVec.toNat_setWidth,Nat.shiftLeft_eq]
  omega

theorem room (hi : i < 45) (w : Word) :
    (base i w).toNat + 256 * cap w < 2^32 := by
  rw [base_nat hi,cap]
  have := (column w).isLt
  have := (extractByte w 5).isLt
  omega

theorem lane_nat (hi : i < 45) (w : Word) :
    (lane i w).toNat = (base i w).toNat + 256 * cap w := by
  have := room hi w
  rw [lane,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (show 256 * cap w < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]

theorem cap_shift (w : Word) :
    (extractByte w 5).zeroExtend 64 <<< (8 : Nat) = BitVec.ofNat 64 (256 * cap w) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.zeroExtend,BitVec.toNat_setWidth,Nat.shiftLeft_eq,
    Nat.mod_mul_mod,BitVec.toNat_ofNat,Nat.mul_comm 256]
  rfl

/-- The high half of word one is exactly the quarter nonce on row 1.
Even an arbitrary saved halfword and cap cannot reach the high half. -/
theorem nonce_serial {q : Word} (held : s.getReg .x30 = q <<< (32 : Nat)) :
    (serial s 1).toNat = 2^32 * (q.toNat % 2^32) + (lane 1 (row s 1)).toNat := by
  have small : (lane 1 (row s 1)).toNat < 2^32 := by
    rw [lane_nat (by decide)]
    exact room (by decide) _
  change (lane 1 (row s 1) ||| s.getReg .x30).toNat = _
  rw [held,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    show q.toNat * 2^32 % 2^64 = 2^32 * (q.toNat % 2^32) by omega,
    Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt small]

private theorem fields (old x y dir : Word) (c d : BitVec 8) :
    column (Forward.packed old x y dir c d) = x.truncate 16 ∧
    extractByte (Forward.packed old x y dir c d) 5 = c := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;>
      simp [column,extractHalfword,Forward.packed,Forward.fields,replaceByte,replaceHalfword]
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [extractByte_getLsbD]
    interval_cases j <;> simp [Forward.packed,replaceByte]

theorem saved_fields (source : MachineState) (saved : row s i = Forward.item source i) :
    column (row s i) = (Forward.ownIndex source (i+1)).truncate 16 ∧
    cap (row s i) = (source.getByte (Forward.capAt i)).toNat := by
  rw [saved,Forward.item,cap]
  exact ⟨(fields _ _ _ _ _ _).1,congrArg BitVec.toNat (fields _ _ _ _ _ _).2⟩

end Alias29.U2752.Verifier.RingPair
