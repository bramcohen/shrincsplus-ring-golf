import Uniform2752JoinTipWords

/-! First lower tip header from the frame word, slot number and three
endpoint bits, in the order in which the image combines them. -/

namespace Uniform2752.JoinHeader
open Uniform2752.JoinPackets
set_option autoImplicit false
set_option maxHeartbeats 500000

def base (p : Producer) : Nat :=
  256 * (1 + 16 * (p.layer.val + 16 * (p.index.val + 4096 * p.level.val)))

private theorem put {x y : PacketWord} {k : Nat} (hx : x.toNat < 2^k)
    (hy : y.toNat * 2^k < 2^64) :
    (x ||| (y <<< k)).toNat = y.toNat * 2^k + x.toNat := by
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq];exact hy),
    Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt hx,Nat.shiftLeft_eq]

theorem assemble (p : Producer) (b : Body) (h n x y z : PacketWord)
    (head : h.toNat = base p) (pick : n.toNat = b.1.val)
    (hx : x.toNat ≤ 1) (hy : y.toNat ≤ 1)
    (bits : x.toNat + 2*y.toNat + 4*z.toNat = b.2.1.val) :
    (h ||| (n <<< (33 : Nat)) ||| (x <<< (40 : Nat)) ||| (y <<< (41 : Nat)) |||
      (z <<< (42 : Nat))) = BitVec.ofNat 64 (header {p with kind := 1} b) := by
  unfold base at head
  have a := put (x := h) (y := n) (k := 33) (by omega) (by omega)
  have c := put (y := x) (k := 40) (lt_of_eq_of_lt a (by omega)) (by omega)
  have d := put (y := y) (k := 41) (lt_of_eq_of_lt c (by omega)) (by omega)
  have e := put (y := z) (k := 42) (lt_of_eq_of_lt d (by omega)) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [e,d,c,a,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fits _ _)]
  simp only [header]
  omega

#print axioms assemble
end Uniform2752.JoinHeader
