import VerifierReferenceChildren

/-! The actual 128-bit words suffice for quotient comparisons.
See ReaderCommonOperands2752. -/
namespace Alias29.U2752.Verifier.Reference.Binding
open ShrincsGolf OracleComp
open Alias29.Images.Startup (Node)
open Uniform2752.Digest (Token)
open Uniform2752.CountScreen hiding row
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
variable {k : Fin 4} {w v : Wire.Sig2752 k}

theorem path_room : ∀ k : Fin 4, ∀ i : Fin 36,
    Wire.pathMod k i * (2^104 * pathRadix (Wire.pathMod k i)) ≤ 2^128 := by
  decide +kernel

theorem split_value {m q u : ℕ} (pos : 0 < m) (mask : m &&& (m-1) ≠ 0)
    (good : Sibling.Good m q u) :
    pathQuotient m (BitVec.ofNat 128 (recover m q u)).toNat = q := by
  let b := m * (q / 131) + u % 2^120 % m
  have small : b < 2^120 := good.resolve_left mask
  have low : b / m = q / 131 := by
    unfold b
    rw [Nat.mul_add_div pos,Nat.div_eq_of_lt (Nat.mod_lt _ pos),Nat.add_zero]
  rw [pathQuotient,if_neg mask,recover,if_neg mask,BitVec.toNat_ofNat]
  change 131 * ((b + (q % 131) * 2^120) % 2^128 % 2^120 / m) +
    (b + (q % 131) * 2^120) % 2^128 / 2^120 = q
  have fit : b + (q % 131) * 2^120 < 2^128 := by omega
  have rem : (b + (q % 131) * 2^120) % 2^120 = b := by omega
  have high : (b + (q % 131) * 2^120) / 2^120 = q % 131 := by omega
  rw [Nat.mod_eq_of_lt fit,rem,high,low,Nat.div_add_mod]

def opposite (w : Wire.Sig2752 k) (i : Fin 36) (u : ℕ) :=
  BitVec.ofNat 128 (recover (Wire.pathMod k i) (w.path i).val u)

theorem path_value (i : Fin 36) (u : ℕ)
    (good : Sibling.Good (Wire.pathMod k i) (w.path i).val u) :
    pathQuotient (Wire.pathMod k i) (opposite w i u).toNat = (w.path i).val := by
  have pos := (Sibling.sizes k i).1
  by_cases mask : Wire.pathMod k i &&& (Wire.pathMod k i - 1) = 0
  · have fit : Wire.pathMod k i * (w.path i).val + u % Wire.pathMod k i < 2^128 := by
      apply lt_of_lt_of_le _ (path_room k i)
      apply (Nat.add_lt_add_left (Nat.mod_lt u pos) _).trans_le
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (w.path i).isLt
    rw [pathQuotient,if_pos mask,opposite,recover,if_pos mask,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt fit,Nat.mul_add_div pos,Nat.div_eq_of_lt (Nat.mod_lt _ pos),Nat.add_zero]
  · exact split_value pos mask good

theorem leaf_value {l : Fin 4} {b : BitVec 144} {u : Draw.Entry l.val}
    (ok : screen w l b = some u) :
    (BitVec.ofNat 128 (LayerFields.combined w l u)).toNat / newCT l.val = (w.leaf l).val := by
  have pass := screen_some.mp ok
  have carry := (Draw.readback l.isLt pass.decoded).1
  have room := LayerCheck.room l
  have fit := pass.small.trans (room.1.trans_lt room.2)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,LayerFields.combined,Nat.mul_comm,
    Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le _) carry),Nat.div_eq_of_lt carry,Nat.add_zero]

theorem top_value {q : Last.Field139} {m : Token} {x : Node} {pk : PublicKey}
    (bound : Last.candidate q m x pk < 131 * 2^120) :
    (BitVec.ofNat 128 (Last.candidate q m x pk)).toNat / 2^19 / 5 / 75723 = q.val := by
  have mark := m.isLt
  have digit : Last.digit x pk < 5 := Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show Last.candidate q m x pk < 2^128 by omega),
    Last.candidate,Last.upper]
  omega

#print axioms path_room
#print axioms split_value
#print axioms path_value
#print axioms leaf_value
#print axioms top_value
end Alias29.U2752.Verifier.Reference.Binding
