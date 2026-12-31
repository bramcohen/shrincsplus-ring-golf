import SignPackValue

/-! Statement and proofs; built by the lead before landing.

Limbs of different fields of the packed record never share an address. -/
namespace Alias29.U2752.SignerLog.Reader
open Alias29.U2752.Signer.PackValue
set_option autoImplicit false

theorem limb_apart {i k a b : Nat} (hi : i < 180) (hk : k < 180) (ne : k ≠ i)
    (ha : a < 3) (hb : b < 3) :
    addr k + BitVec.ofNat 64 (8*b) ≠ addr i + BitVec.ofNat 64 (8*a) := by
  intro h
  have h' := congrArg BitVec.toNat h
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat] at h'
  rw [Nat.mod_eq_of_lt (by omega : 0x70000 + 24*k < 2^64),
    Nat.mod_eq_of_lt (by omega : 0x70000 + 24*i < 2^64),
    Nat.mod_eq_of_lt (by omega : 8*b < 2^64), Nat.mod_eq_of_lt (by omega : 8*a < 2^64),
    Nat.mod_eq_of_lt (by omega : 0x70000 + 24*k + 8*b < 2^64),
    Nat.mod_eq_of_lt (by omega : 0x70000 + 24*i + 8*a < 2^64)] at h'
  omega

#print axioms limb_apart
end Alias29.U2752.SignerLog.Reader
