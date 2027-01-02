import VerifierCombine2752
import VerifierSiblingWords

/-! The record contract at one of the 36 slots of the selected path
profile. Include the padded high digit allowed by the wire layout. -/
namespace Alias29.U2752.Verifier.Sibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Last (wide)
open Wire (pathMod)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def current (s : MachineState) := wide (s.getReg .x20) (s.getReg .x21)

def body (m q x : ℕ) := m * (q / 131) + x % 2^120 % m

/-- The split branch checks the reconstructed low part before the
radix-131 digit is inserted. The masked branch has no range check. -/
def Good (m q x : ℕ) : Prop := m &&& (m-1) = 0 ∨ body m q x < 2^120

structure Entry (s : MachineState) (k : Fin 4) (i : Fin 36) (q : ℕ) : Prop where
  ptr : s.getReg .x24 = Combine.slot 0x5000 i.val
  field : Combine.record s (s.getReg .x24) = q
  modulus : (s.getMem (s.getReg .x24 + 24)).toNat = pathMod k i
  bound : q < 2^104 * pathRadix (pathMod k i)

variable {s : MachineState} {k : Fin 4} {i : Fin 36} {q : ℕ}

/-- Products fit even before a failed split. For the short path the
full wire radix times the modulus is exactly the node radix. -/
private theorem table : ∀ k : Fin 4, ∀ i : Fin 36,
    let m := pathMod k i
    m * (2^104 * pathRadix m) ≤ 2^128 ∧
    (m &&& (m-1) = 0 → m = 2^m.log2 ∧ m.log2 ≤ 64 ∧
      m * (2^104 * pathRadix m) = 131 * 2^120) := by
  decide +kernel

theorem sizes (k : Fin 4) (i : Fin 36) : 0 < pathMod k i ∧ pathMod k i ≤ 512 :=
  let h := path_moduli k _ (Wire.pathMod_mem k i)
  ⟨h.1, h.2.1⟩

theorem Entry.loaded (e : Entry s k i q) :
    wide (s.getMem (s.getReg .x24)) (s.getMem (s.getReg .x24 + 8)) = q := by
  have hi := (table k i).1
  have lo := (sizes k i).1
  have fit := (Nat.le_mul_of_pos_left _ lo).trans hi
  obtain ⟨a,b,_⟩ := Combine.readback e.field
  rw [wide, a, b]
  have := e.bound
  omega

theorem Entry.valid (e : Entry s k i q) (off : Word)
    (hi : off.toNat ≤ 24) (al : off.toNat % 8 = 0) :
    accessValid (s.getReg .x24 + off) 8 = true := by
  have index := i.isLt
  rw [e.ptr, Combine.slot]
  simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  constructor <;> omega

theorem Entry.product (e : Entry s k i q) {a d : ℕ} (small : a ≤ q) (digit : d < pathMod k i) :
    pathMod k i * a + d < pathMod k i * (2^104 * pathRadix (pathMod k i)) := by
  have room := Nat.lt_of_le_of_lt small e.bound
  exact (Nat.add_lt_add_left digit _).trans_le (by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ room)

theorem Entry.body_fit (e : Entry s k i q) :
    body (pathMod k i) q (current s) < 2^128 :=
  (e.product (Nat.div_le_self q 131) (Nat.mod_lt _ (sizes k i).1)).trans_le (table k i).1

theorem Entry.short_fit (e : Entry s k i q) (mask : pathMod k i &&& (pathMod k i - 1) = 0) :
    pathMod k i * q + current s % pathMod k i < 131 * 2^120 :=
  (e.product le_rfl (Nat.mod_lt _ (sizes k i).1)).trans_eq ((table k i).2 mask).2.2

theorem mask_eq (k : Fin 4) (i : Fin 36) (a b : Word)
    (mask : pathMod k i &&& (pathMod k i - 1) = 0) :
    a.toNat &&& (pathMod k i - 1) = wide a b % pathMod k i := by
  obtain ⟨pow,lim,_⟩ := (table k i).2 mask
  have dvd : pathMod k i ∣ 2^64 := pow.symm ▸ Nat.pow_dvd_pow 2 lim
  rw [wide, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd dvd, Nat.zero_mul,
    Nat.zero_mod, Nat.add_zero, Nat.mod_mod, pow, Nat.and_two_pow_sub_one_eq_mod]

theorem matched (k : Fin 4) (i : Fin 36) {x y : ℕ} (bound : y < 131 * 2^120)
    (label : x % 2^120 % pathMod k i = y % 2^120 % pathMod k i) :
    Good (pathMod k i) (pathQuotient (pathMod k i) y) x := by
  by_cases mask : pathMod k i &&& (pathMod k i - 1) = 0
  · exact .inl mask
  right
  rw [body, pathQuotient, if_neg mask, Nat.mul_add_div (by decide : 0 < 131),
    Nat.div_eq_of_lt (by omega : y / 2^120 < 131), Nat.add_zero, label,
    Nat.add_comm, Nat.mod_add_div]
  exact Nat.mod_lt _ (by decide)

end Alias29.U2752.Verifier.Sibling
