import Wire2752Sig
import VerifierPositionLoaded

/-! Statement and proofs; built by the lead before landing.

The salt is field zero of the signature, width 92 and radix one, so the low 92 bits of the
packed bytes are the salt, and the verifier's salt reader (the two slices at bits 0 and 64)
returns exactly the typed salt of the signature (`pack_salt`). The first HASH of the verifier
is then the message query of that salt (`answer_pack`). -/
namespace Alias29.U2752.Wire
open Alias29.U2752.Verifier
open ShrincsGolf
set_option autoImplicit false
set_option maxRecDepth 12000

/-- The two adjacent slices at bits 64 and 0 are the low 92 bits. -/
theorem concat_low (z : Bytes 2752) :
    (z.extractLsb' 64 28 ++ z.extractLsb' 0 64).toNat = z.toNat % 2^92 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [BitVec.testBit_toNat, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    Nat.testBit_mod_two_pow]
  by_cases h1 : j < 64
  · have h2 : j < 92 := by omega
    simp [h1, h2]
  · by_cases h2 : j < 92
    · simp [h1, h2, show j - 64 < 28 by omega, show 64 + (j - 64) = j by omega]
    · simp [h1, h2, show ¬ j - 64 < 28 by omega]

theorem two_pow_dvd : 2^92 ∣ 256^2549 := by
  have e : (256 : Nat)^2549 = 2^(8*2549) := by
    rw [show (256 : Nat) = 2^8 from rfl, ← Nat.pow_mul]
  rw [e]
  exact Nat.pow_dvd_pow 2 (by omega)

/-- The low 92 bits of the packed signature are the salt. -/
theorem pack_mod {k : Fin 4} (sig : Sig2752 k) : (pack sig).toNat % 2^92 = sig.salt.val := by
  obtain ⟨e, _, _⟩ := pack_toNat sig
  have key : ∃ a b : Nat, Split.refPack (layout k) (fields sig) =
      (sig.salt.val % 2^92 + 2^92 * a, b) := ⟨_, _, rfl⟩
  obtain ⟨a, b, hab⟩ := key
  obtain ⟨c, hc⟩ := two_pow_dvd
  rw [e, hab, hc]
  dsimp only
  have lt := sig.salt.isLt
  rw [Nat.mul_assoc]
  generalize c * b = w
  omega

theorem pack_salt {k : Fin 4} (sig : Sig2752 k) :
    (SaltReader.salt (pack sig) 0 64 64 28).val = sig.salt.val := by
  have v : (SaltReader.salt (pack sig) 0 64 64 28).val =
      (pack sig).toNat % 2^92 := by
    rw [SaltReader.salt, ZMod.val_natCast, concat_low]
    exact Nat.mod_mod _ _
  rw [v]
  exact pack_mod sig

#print axioms concat_low
#print axioms pack_mod
#print axioms pack_salt
end Alias29.U2752.Wire

namespace Alias29.U2752.Verifier.Locate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option autoImplicit false

/-- The first HASH of the verifier is the message query of the salt read from its input. -/
theorem answer_eq (h : Hash) (input : ShrincsGolf.Input size .verify)
    (c : Contest.SaltWire.Salt) (e : SaltReader.salt input.2.2 0 64 64 28 = c) :
    answer h input = h (msg c input.1) :=
  congrArg (fun c => h (msg c input.1)) e

theorem salt_pack_cast {k : Fin 4} (sig : Wire.Sig2752 k) :
    SaltReader.salt (Wire.pack sig) 0 64 64 28 =
      ((sig.salt.val : Nat) : Contest.SaltWire.Salt) := by
  apply ZMod.val_injective
  rw [Wire.pack_salt, ZMod.val_natCast, Nat.mod_eq_of_lt sig.salt.isLt]

/-- The first HASH of the verifier on a packed signature is the message query of its salt. -/
theorem answer_pack (h : Hash) {k : Fin 4} (sig : Wire.Sig2752 k)
    (input : ShrincsGolf.Input size .verify) (hin : input.2.2 = Wire.pack sig) :
    answer h input = h (msg ((sig.salt.val : Nat) : Contest.SaltWire.Salt) input.1) :=
  answer_eq h input _ ((congrArg (fun z => SaltReader.salt z 0 64 64 28) hin).trans
    (salt_pack_cast sig))

#print axioms answer_eq
#print axioms salt_pack_cast
#print axioms answer_pack
end Alias29.U2752.Verifier.Locate
