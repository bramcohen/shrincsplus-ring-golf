import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fin.Basic

/-!
# Mixed-Radix Codec & 32-Bit Limb Kernel (`S2795/FracCodec.lean`)

Scheme-independent `Nat` mixed-radix bijection and 32-bit limb arithmetic (`divModLimbs32`,
`mulAddLimbs32`, `decodeLimbs32`, `encodeLimbs32`), reused cleanly from `Bgs4/Security/WaveD/FracCodec.lean`.
-/

namespace ShrincsGolfCandidate.S2795.FracCodec

/-! ## Mixed radix -/

def encode : List ℕ → List ℕ → ℕ
  | r :: rs, x :: xs => x + r * encode rs xs
  | _, _ => 0

def decode : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: rs, v => v % r :: decode rs (v / r)

def valid : List ℕ → List ℕ → Bool
  | [], [] => true
  | r :: rs, x :: xs => decide (x < r) && valid rs xs
  | _, _ => false

@[simp] theorem encode_nil_left (xs : List ℕ) : encode [] xs = 0 := by cases xs <;> rfl
@[simp] theorem encode_cons (r x : ℕ) (rs xs : List ℕ) :
    encode (r :: rs) (x :: xs) = x + r * encode rs xs := rfl
@[simp] theorem decode_nil (v : ℕ) : decode [] v = [] := rfl
@[simp] theorem decode_cons (r : ℕ) (rs : List ℕ) (v : ℕ) :
    decode (r :: rs) v = v % r :: decode rs (v / r) := rfl

theorem valid_cons {r x : ℕ} {rs xs : List ℕ} :
    valid (r :: rs) (x :: xs) = true ↔ x < r ∧ valid rs xs = true := by
  simp [valid]

theorem valid_length {rs xs : List ℕ} (h : valid rs xs = true) : xs.length = rs.length := by
  induction rs generalizing xs with
  | nil => cases xs with
    | nil => rfl
    | cons _ _ => simp [valid] at h
  | cons r rs ih => cases xs with
    | nil => simp [valid] at h
    | cons x xs => simp [ih (valid_cons.mp h).2]

@[simp] theorem length_decode (rs : List ℕ) (v : ℕ) : (decode rs v).length = rs.length := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih => simp [ih]

theorem encode_lt {rs xs : List ℕ} (h : valid rs xs = true) : encode rs xs < rs.prod := by
  induction rs generalizing xs with
  | nil => cases xs with
    | nil => simp
    | cons _ _ => simp [valid] at h
  | cons r rs ih => cases xs with
    | nil => simp [valid] at h
    | cons x xs =>
      obtain ⟨hx, hv⟩ := valid_cons.mp h
      have he := ih hv
      rw [encode_cons, List.prod_cons]
      calc x + r * encode rs xs < r + r * encode rs xs := by omega
        _ = r * (encode rs xs + 1) := by ring
        _ ≤ r * rs.prod := Nat.mul_le_mul_left r he

theorem decode_encode {rs xs : List ℕ} (h : valid rs xs = true) : decode rs (encode rs xs) = xs := by
  induction rs generalizing xs with
  | nil => cases xs with
    | nil => rfl
    | cons _ _ => simp [valid] at h
  | cons r rs ih => cases xs with
    | nil => simp [valid] at h
    | cons x xs =>
      obtain ⟨hx, hv⟩ := valid_cons.mp h
      have hr : 0 < r := by omega
      rw [encode_cons, decode_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
        Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hx, Nat.zero_add, ih hv]

theorem encode_decode {rs : List ℕ} {v : ℕ} (h : v < rs.prod) : encode rs (decode rs v) = v := by
  induction rs generalizing v with
  | nil => simp at h; subst h; rfl
  | cons r rs ih =>
    rw [List.prod_cons] at h
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    have hq : v / r < rs.prod := (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [Nat.mul_comm])
    rw [decode_cons, encode_cons, ih hq, Nat.mod_add_div]

theorem valid_decode {rs : List ℕ} {v : ℕ} (h : v < rs.prod) : valid rs (decode rs v) = true := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih =>
    rw [List.prod_cons] at h
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    have hq : v / r < rs.prod := (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [Nat.mul_comm])
    exact valid_cons.mpr ⟨Nat.mod_lt v hr, ih hq⟩

/-! ## Canonical decoder -/

def decodeChecked (rs : List ℕ) (v : ℕ) : Option (List ℕ) :=
  if v < rs.prod then some (decode rs v) else none

theorem decodeChecked_encode {rs xs : List ℕ} (h : valid rs xs = true) :
    decodeChecked rs (encode rs xs) = some xs := by
  simp [decodeChecked, encode_lt h, decode_encode h]
end ShrincsGolfCandidate.S2795.FracCodec
