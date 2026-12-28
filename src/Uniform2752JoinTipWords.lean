import Uniform2752JoinWords

/-! The second tip call clears the endpoint mask while keeping the nonce.
The reply decoder uses 55 or 56 middle bits according to the layer. -/

namespace Uniform2752.JoinTipWords
open Uniform2752.JoinPackets Uniform2752.JoinProducer Uniform2752.JoinClean
open Uniform2752.JoinHeap
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def tag (x : PacketWord) := ((x <<< (24 : Nat)) >>> (24 : Nat)) + 2048

theorem tag_eq (p : Producer) (b : Body) (a : BitVec 256) :
    tag (.ofNat 64 (header {p with kind := 1} b)) =
      .ofNat 64 (header {p with kind := 9} (second b.1 a)) := by
  apply BitVec.eq_of_toNat_eq
  rw [tag,BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    show (2048 : PacketWord).toNat = 2048 by rfl]
  have := fits {p with kind := 1} b
  have := fits {p with kind := 9} (second b.1 a)
  simp only [header,second] at *
  omega

def middle (k : Nat) (a : BitVec 256) :=
  (a.extractLsb' 64 64 <<< (64-k)) >>> (64-k)

def high (k : Nat) (a : BitVec 256) :=
  ((a.extractLsb' 128 64 % (131 : PacketWord)) <<< k) ||| middle k a

theorem middle_val (k : Nat) (hk : k = 55 ∨ k = 56) (a : BitVec 256) :
    (middle k a).toNat = a.toNat / 2^64 % 2^k := by
  rw [middle,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.extractLsb'_toNat,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  rcases hk with rfl | rfl <;> omega

theorem high_val (k : Nat) (hk : k = 55 ∨ k = 56) (a : BitVec 256) :
    (high k a).toNat = ((a.extractLsb' 128 64).toNat % 131) * 2^k + a.toNat / 2^64 % 2^k := by
  have lt : (middle k a).toNat < 2^k := by
    rw [middle_val _ hk]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [high,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_umod,
    show (131 : PacketWord).toNat = 131 by rfl,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; rcases hk with rfl | rfl <;> omega),
    ← Nat.shiftLeft_add_eq_or_of_lt lt,Nat.shiftLeft_eq,middle_val _ hk]

theorem reduced (T : Tree) (j : Nat) (k : Nat) (hk : k = 55 ∨ k = 56)
    (width : bits T j = 64+k) (a : BitVec 256) :
    node (decode T j a) = (a.extractLsb' 0 64,high k a) := by
  apply JoinWords.node_of
  change JoinSplit.value (bits T j) a = _
  rw [width,JoinSplit.value,high_val k hk,BitVec.extractLsb'_toNat,BitVec.extractLsb'_toNat,
    BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  rcases hk with rfl | rfl <;> omega

#print axioms tag_eq
#print axioms reduced
end
end Uniform2752.JoinTipWords
