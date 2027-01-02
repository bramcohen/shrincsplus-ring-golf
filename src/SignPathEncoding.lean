import SignPathModuli
import Alias29PkArithmetic

/-! The two words produced by the RV64 path divider encode the
corresponding canonical quotient in the wire profile. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open HT3 (word low high test upper quotient value multiplied encoded)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1900000

private theorem test_eq {m : Nat} (pos : 0 < m) (lim : m ≤ 512) :
    test (word m) = 0 ↔ m &&& (m-1) = 0 := by
  have mw : (word m).toNat = m := Nat.mod_eq_of_lt (by omega)
  rw [← BitVec.toNat_inj,test,BitVec.toNat_and,BitVec.toNat_add,mw,
    show (0xffffffffffffffff#64).toNat = 2^64-1 from rfl,
    show (0 : Word).toNat = 0 from rfl,
    show (m + (2^64-1)) % 2^64 = m-1 by omega, Nat.and_comm]

private theorem strip_eq (x y : Word) :
    value x ((y <<< (8 : Nat)) >>> (8 : Nat)) = value x y % 2^120 ∧
      (y >>> (56 : Nat)).toNat = value x y / 2^120 := by
  simp only [value,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have hx := x.isLt
  omega

private theorem limbs (q d : Nat) (hq : q < 2^120) (hd : d < 131) :
    let l := q % 2^64
    let h := q / 2^64
    let w := l*131 % 2^64
    let z := h*131 % 2^64 + l*131 / 2^64
    (w+d)%2^64 = (131*q+d)%2^64 ∧
    (z%2^64 + (if (w+d)%2^64 < d then 1 else 0)) % 2^64 =
      (131*q+d)/2^64 % 2^64 := by
  intro l h w z
  have hsmall : h*131 < 2^64 := by unfold h; omega
  unfold z
  rw [Nat.mod_eq_of_lt hsmall]
  have carry : (if (w + d) % 2^64 < d then 1 else 0) = (w + d) / 2^64 := by
    have : w < 2^64 := Nat.mod_lt _ (by decide)
    split <;> omega
  rw [carry, Nat.mod_add_mod]
  constructor
  · unfold l
    omega
  · congr 1
    unfold w h l
    omega

private theorem multiplied_eq (q : Nat) (d : Word) (hq : q < 2^120) (hd : d.toNat < 131) :
    multiplied (low q) (high q) d = (low (131*q+d.toNat), high (131*q+d.toNat)) := by
  have lo : (low q).toNat = q % 2^64 := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hi : (high q).toNat = q / 2^64 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨a,b⟩ := limbs q d.toNat hq hd
  simp only [multiplied,Prod.mk.injEq,← BitVec.toNat_inj,BitVec.toNat_add,
    Alias29.Images.Pk.rv64_mulhu_toNat, BitVec.toNat_mul,BitVec.ult,decide_eq_true_eq,
    lo,hi,show (131 : Word).toNat = 131 from rfl,apply_ite BitVec.toNat,
    show (1 : Word).toNat = 1 from rfl,show (0 : Word).toNat = 0 from rfl]
  exact ⟨a.trans (Nat.mod_mod _ _).symm,b⟩

theorem encoded_eq {m : Nat} (x y : Word) (pos : 0 < m) (lim : m ≤ 512)
    (bound : value x y < 131 * 2^120) :
    encoded x y (word m) =
      (low (Verifier.pathQuotient m (value x y)), high (Verifier.pathQuotient m (value x y))) := by
  have mw : (word m).toNat = m := Nat.mod_eq_of_lt (by omega)
  simp only [encoded,quotient,upper,test_eq pos lim,mw,Verifier.pathQuotient]
  split
  · rfl
  · obtain ⟨strip, digit⟩ := strip_eq x y
    rw [strip,← digit]
    apply multiplied_eq
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
    · rw [digit]; omega

theorem encoded_field (k : Fin 4) (i : Fin 36) (x y : Word) (bound : value x y < 131 * 2^120) :
    let v := Wire.pathField k i (value x y) bound
    encoded x y (word (Wire.pathMod k i)) = (low v.val, high v.val) := by
  have h := Verifier.path_moduli k _ (Wire.pathMod_mem k i)
  exact encoded_eq x y h.1 h.2.1 bound

end Alias29.U2752.Signer.Scan.PathWire
