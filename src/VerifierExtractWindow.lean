import ExtractFacts
import ExtractWindow
import OutputStores2752

/-! Read the 128-bit window used by combine from the actual signature.
The last window can include some of the high strip. -/
namespace Alias29.U2752.Verifier.Extract
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ExtractRun ExtractWindow
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 25000
open ShrincsGolfCandidate.S2795.Wire (unpackWord)

private theorem triple (x : Nat) :
    x % 2^64 + 2^64 * (x / 2^64 % 2^64) + 2^128 * (x / 2^128 % 2^64) = x % 2^192 := by
  omega

private theorem drop_high (x o : Nat) (ho : o < 64) :
    x % 2^192 / 2^o % 2^128 = x / 2^o % 2^128 := by
  rw [show (2:Nat)^192 = 2^o * 2^(192-o) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

theorem slice (sig : Bytes 2752) (j : Nat) (o : Word) (small : o.toNat < 64) :
    let x := win (unpackWord sig j) (unpackWord sig (j+1)) (unpackWord sig (j+2)) o
    x.2 ++ x.1 = sig.extractLsb' (64*j + o.toNat) 128 := by
  intro x
  apply BitVec.eq_of_toNat_eq
  have h := win_value (unpackWord sig j) (unpackWord sig (j+1)) (unpackWord sig (j+2)) o small
  change x.1.toNat + 2^64 * x.2.toNat = _ at h
  rw [BitVec.toNat_append, Nat.or_comm, nat_lor_eq_add_of_shift x.1.isLt, Nat.mul_comm _ (2^64), h]
  simp only [unpackWord, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [show 64*(j+1) = 64*j+64 by omega, show 64*(j+2) = 64*j+128 by omega]
  simp only [pow_add, ← Nat.div_div_eq_div_mul]
  rw [triple, drop_high _ _ small, ← pow_add]

variable {s : MachineState} {pos : Nat}

theorem offset (p : (aW s).toNat = pos) : (oo s).toNat = pos % 64 := by
  rw [oo, BitVec.toNat_and, p]
  exact Nat.and_two_pow_sub_one_eq_mod _ 6

theorem address (p : (aW s).toNat = pos) :
    aA s = Pack.addr 80 (pos/64) := by
  apply BitVec.eq_of_toNat_eq
  rw [aA, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, p,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Pack.addr]
  change ((pos/64 * 8) % 2^64 + 80) % 2^64 = (80 + 8*(pos/64)) % 2^64
  omega

private theorem next (j k : Nat) :
    Pack.addr 80 j + BitVec.ofNat 64 (8*k) = Pack.addr 80 (j+k) := by
  rw [Pack.addr, Pack.addr, ← BitVec.ofNat_add, Nat.mul_add, Nat.add_assoc]

theorem aligned (p : (aW s).toNat = pos) (fit : pos ≤ 8*2549) :
    accessValid (aA s) 8 = true ∧ accessValid (aA s + 8#64) 8 = true ∧
    accessValid (aA s + 16#64) 8 = true := by
  rw [address p, next (pos/64) 1, next (pos/64) 2]
  exact ⟨Pack.access (by decide) (by decide) (by omega),
    Pack.access (by decide) (by decide) (by omega), Pack.access (by decide) (by decide) (by omega)⟩

def pair (s : MachineState) :=
  win (s.getMem (aA s)) (s.getMem (aA s + 8#64)) (s.getMem (aA s + 16#64)) (oo s)

theorem window {sig : Bytes 2752} (buf : readBuffer s 80 2752 = sig)
    (p : (aW s).toNat = pos) (fit : pos ≤ 8*2549) :
    (pair s).2 ++ (pair s).1 = sig.extractLsb' pos 128 := by
  have mem := (Pack.read_iff s 80 344 sig (by decide) (by decide)).mp buf
  have h := slice sig (pos/64) (oo s) (by rw [offset p]; omega)
  rw [offset p, Nat.div_add_mod] at h
  rw [pair, address p, next (pos/64) 1, next (pos/64) 2,
    mem _ (by omega), mem _ (by omega), mem _ (by omega)]
  exact h

#print axioms slice
#print axioms window
end Alias29.U2752.Verifier.Extract
