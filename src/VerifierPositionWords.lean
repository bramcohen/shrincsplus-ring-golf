import Alias29DigestGateSteps

/-! The little-endian words used by the 2,752-byte verifier address the
same weighted rectangle as the accepted digest layout. -/
namespace Alias29.U2752.Verifier.Locate
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.U2754.Digest (limbs base p)
open Uniform2752.Digest (good)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

/-- x6, x7 and x15 after the digest gate, as natural numbers. -/
def cell (lo hi q : ℕ) :=
  (lo / 2^18 % 128 + 128 * (hi % 39)) +
    4992 * ((lo / 2^25 % 16 + 16 * (hi / 39 % 135)) + 2160 * (q % 29))

theorem cell_lt (lo hi q : ℕ) : cell lo hi q < 312698880 := by
  unfold cell
  omega

/-- The two multiply-adds and the low-bit insertions in `position`. -/
def word (x y q : Word) : Word :=
  ((rv64_remu q 29 * 2160#64 + (rv64_remu (rv64_divu y 39) 135 <<< 4) +
    ((x >>> 25) &&& 15#64)) * 4992#64 + (rv64_remu y 39 <<< 7)) + ((x >>> 18) &&& 127)

private theorem mask (x m : Word) (k b : ℕ) (hm : m.toNat = 2^b - 1) :
    ((x >>> k) &&& m).toNat = x.toNat / 2^k % 2^b := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hm,
    Nat.and_two_pow_sub_one_eq_mod]

theorem second (x : Word) :
    ((x >>> 9) &&& 511#64).toNat = x.toNat / 512 % 512 :=
  mask x 511 9 9 rfl

theorem word_nat (x y q : Word) :
    (word x y q).toNat = cell x.toNat y.toNat q.toNat := by
  have a : (rv64_remu q 29).toNat = q.toNat % 29 := BitVec.toNat_umod
  have b : (rv64_remu (rv64_divu y 39) 135).toNat = y.toNat / 39 % 135 :=
    BitVec.toNat_umod
  have c : (rv64_remu y 39).toNat = y.toNat % 39 := BitVec.toNat_umod
  simp only [word, cell, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, a, b, c, mask x 15#64 25 4 rfl, mask x 127 18 7 rfl,
    show (2160#64).toNat = 2160 by rfl, show (4992#64).toNat = 4992 by rfl]
  omega

/-- Natural index from the four limbs of the message HASH. -/
def indexOf (a : BitVec 256) :=
  let x := limbs a.toFin
  cell x.1.val x.2.1.val ((x.2.1.val / base * 33546 + x.2.2.2.val / p) / 75723)

theorem index_lt (a : BitVec 256) : indexOf a < 312698880 := cell_lt _ _ _

private theorem low64 (a : BitVec 256) :
    (unpackWord a 0).toNat = (limbs a.toFin).1.val % 2^64 := by
  rw [unpackWord, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  change a.toNat / 1 % 2^64 = (a.toNat % 2^64 + 2^64 * _) % 2^64
  rw [Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_mod]

variable {a : BitVec 256} {s : MachineState}

/-- The first 9-bit digit stays in the first word of the HASH output. -/
theorem firstDigit (h : good a) (d : ShrincsGolf.Riscv.readBuffer s 4160 32 = a) :
    (s.getMem 4160).toNat % 512 = (Uniform2752.Digest.layout ⟨a,h⟩).1.1.1.val := by
  have w : s.getMem 4160 = unpackWord a 0 :=
    (Pack.read_iff s 4160 4 a (by decide) (by decide)).mp d 0 (by decide)
  rw [w, low64]
  change _ = (limbs a.toFin).1.val % 512
  omega

theorem parsed (out : DigestGate.Parsed a s) :
    (word (s.getReg .x6) (s.getReg .x7) (s.getReg .x15)).toNat = indexOf a := by
  have carry (q : Word) : (rv64_divu q 75723).toNat = q.toNat / 75723 := BitVec.toNat_udiv
  rw [word_nat, out.raw, out.first, out.carry, carry, DigestGate.combine_nat,
    low64, DigestGate.v_nat, DigestGate.z_nat]
  simp only [cell, indexOf]
  generalize (limbs a.toFin).1.val = x
  omega

/-- x13 is the second 9-bit digit. The two coordinates and the
multiplicity index come from the very same packet as x17's token. -/
theorem packet (out : DigestGate.Parsed a s) (h : good a) :
    let u := (Uniform2752.Digest.layout ⟨a,h⟩).1
    ((s.getReg .x6 >>> 9) &&& 511#64).toNat = u.1.2.2.1.val ∧
    point (indexOf a) = (u.1.2.1.val, u.1.2.2.2.val, u.2.2.1.val) := by
  dsimp only
  constructor
  · rw [second, out.raw, low64]
    change _ = (limbs a.toFin).1.val / 512 % 512
    omega
  · let x := limbs a.toFin
    let q := (x.2.1.val / base * 33546 + x.2.2.2.val / p) / 75723
    have eq : indexOf a = (x.1.val / 512 / 512 % 128 + 128 * (x.2.1.val % base % 39)) +
        4992 * ((x.1.val / 512 / 512 / 128 % 16 + 16 * (x.2.1.val % base / 39 % 135)) +
          2160 * (q % 29)) := by
      change cell x.1.val x.2.1.val q = _
      unfold cell base
      omega
    rw [eq]
    rfl

end Alias29.U2752.Verifier.Locate
