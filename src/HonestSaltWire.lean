import Alias29Query
import HonestRetryQueries

/-! Section 3.2. The tag-2 and tag-3 one-block formats in Alias29StartSalt
and Alias29HotRun, independent of the excluded sign image. The argument only
needs the six input words, even for an arbitrary initial machine state.
The counter arithmetic follows Alias29ColumnMessage.layout. -/

namespace Alias29.Contest.SaltWire
open ShrincsGolf RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Wire
set_option maxRecDepth 5000
set_option maxHeartbeats 500000

abbrev Salt := ZMod (2^92)

def block (s : MachineState) (tag lo hi : Word) : Query :=
  mkQuery 1 (by decide) fun
    | 0 => tag
    | 1 => lo
    | 2 => hi
    | 3 => s.getMem 48
    | 4 => s.getMem 56
    | 5 => s.getMem 64
    | 6 => s.getMem 72
    | _ => 0

def seed (s : MachineState) := block s 2 (s.getMem 0) (s.getMem 8)

def message (s : MachineState) (r : Salt) :=
  block s 3 (BitVec.ofNat 64 r.val) (BitVec.ofNat 64 (r.val / 2^64))

def start (a : BitVec 256) : Salt := a.toNat

/-- The low 64 bits add modulo 2^64. Keep the low 28 bits of the high
word after adding the carry, just as in Alias29ScanInput. -/
def stream (s : MachineState) (a : BitVec 256) (i : Word) : Query :=
  let lo := a.extractLsb' 0 64
  let hi := (a.extractLsb' 64 64 <<< (36 : Nat)) >>> (36 : Nat)
  let hi' := hi + if BitVec.ult (lo+i) lo then 1 else 0
  block s 3 (lo+i) ((hi' <<< (36 : Nat)) >>> (36 : Nat))

theorem seed_ne (s : MachineState) (r : Salt) : message s r ≠ seed s := by
  intro e
  have h := congrArg (fun q : Query => unpackWord q.2 0) e
  simp only [message, seed, block, query_word 1 (by decide) _ (show 0 < 8*1 by decide)] at h
  exact (by decide : (3 : Word) ≠ 2) h

theorem message_injective (s : MachineState) : Function.Injective (message s) := by
  intro r t e
  have eq (i : Nat) := congrArg (fun q : Query => unpackWord q.2 i) e
  have x := eq 1
  have y := eq 2
  simp only [message, block, query_word 1 (by decide) _ (show 1 < 8*1 by decide)] at x
  simp only [message, block, query_word 1 (by decide) _ (show 2 < 8*1 by decide)] at y
  have x' := congrArg BitVec.toNat x
  have y' := congrArg BitVec.toNat y
  simp only [BitVec.toNat_ofNat] at x' y'
  have p := ZMod.val_lt r
  have q := ZMod.val_lt t
  apply ZMod.val_injective
  omega

theorem stream_eq (s : MachineState) (a : BitVec 256) (i : Word) :
    stream s a i = message s (start a + (i.toNat : Salt)) := by
  have v : (start a + (i.toNat : Salt)).val = (a.toNat + i.toNat) % 2^92 := by
    rw [start, ← Nat.cast_add, ZMod.val_natCast]
  have ult (x y : Word) : BitVec.ult x y = decide (x.toNat < y.toNat) := by simp [BitVec.ult]
  have ii := i.isLt
  unfold stream message
  rw [v]
  apply congr (congrArg (block s 3) _) _
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.extractLsb'_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    split_ifs <;> simp only [BitVec.reduceToNat] <;> omega

/-- An attempt index is a machine word, so this supports both 2^25 and
2^26 visits and allows wraparound of the salt. -/
theorem stream_index {fuel : Nat} (len : fuel ≤ 2^64) (s : MachineState)
    (a : BitVec 256) (i : Fin fuel) :
    stream s a (BitVec.ofNat 64 i.val) = message s (start a + (i.val : Salt)) := by
  rw [stream_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (i.isLt.trans_le len)]

theorem stream_injective {fuel : Nat} (len : fuel ≤ 2^64) (s : MachineState) (a : BitVec 256) :
    Function.Injective (fun i : Fin fuel => stream s a (BitVec.ofNat 64 i.val)) := by
  intro i j e
  dsimp only at e
  rw [stream_index len, stream_index len] at e
  exact (counters (len.trans (by decide : 2^64 ≤ 2^92))).injective
    (add_left_cancel (message_injective s e))

#print axioms seed_ne
#print axioms message_injective
#print axioms stream_eq
#print axioms stream_index
#print axioms stream_injective
end Alias29.Contest.SaltWire
