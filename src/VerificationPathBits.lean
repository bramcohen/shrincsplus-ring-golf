import VerificationPathSlots
import Uniform2754ImagesSignature

/-! Reading a single low field by shifting and masking.
The general lemma allows any list of widths. The application to the
public serializer uses its own 4,112-bit stream and 2,754-byte layout. -/

namespace Alias29.U2752.PathSlots
open Alias29.U2754.Images.Format
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 24000

def radices (ws : List Nat) := ws.map (fun w => 2^w)

def digit : (rs : List Nat) → Digits rs → Nat → Option Nat
  | [], _, _ => none
  | _::_, d, 0 => some d.1.val
  | _::rs, d, k+1 => digit rs d.2 k

def offset (ws : List Nat) (k : Nat) := (ws.take k).sum

def slice (ws : List Nat) (k x : Nat) :=
  x / 2^(offset ws k) % 2^(ws.getD k 0)

/-- Random access agrees with selecting from the mixed-radix digits. -/
theorem slice_join (ws : List Nat) (d : Digits (radices ws))
    (k : Nat) (h : k < ws.length) :
    digit (radices ws) d k = some (slice ws k (join (radices ws) d)) := by
  induction ws generalizing k with
  | nil => simp at h
  | cons w ws ih =>
    change digit (2^w :: radices ws) d k =
      some (slice (w::ws) k (join (2^w :: radices ws) d))
    have lo : d.1.val < 2^w := d.1.isLt
    cases k with
    | zero =>
      change some d.1.val = some ((d.1.val + 2^w * join (radices ws) d.2) / 2^0 % 2^w)
      rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo]
    | succ k =>
      change digit (radices ws) d.2 k =
        some (slice (w::ws) (k+1) (d.1.val + 2^w * join (radices ws) d.2))
      rw [ih d.2 k (Nat.lt_of_succ_lt_succ h), slice, slice,
        List.getD_cons_succ, offset, offset, List.take_succ_cons, List.sum_cons,
        Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt lo, Nat.zero_add]

private theorem join_concat (rs ss : List Nat) (x : Digits rs) (y : Digits ss) :
    join (rs ++ ss) ((concat rs ss).put (x, y)) =
      join rs x + rs.prod * join ss y := by
  induction rs with
  | nil => simp [concat, join]
  | cons r rs ih =>
    change x.1.val + r * join (rs ++ ss) ((concat rs ss).put (x.2, y)) = _
    rw [ih, join, List.prod_cons, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem join_relist {rs ss : List Nat} (h : rs = ss) (x : Digits rs) :
    join ss ((relist h).put x) = join rs x := by subst ss; rfl

private theorem lowCode_join (p : Prefix) :
    join front (lowCode.put p) / 2^15960 % 2^4112 = p.stream.val := by
  let rs := List.replicate 133 (2^120)
  let x := (common (2^120) 133).put p.lo
  let y := (prefixParts.put p).2
  have he : rs ++ prefixFields = front := by decide +kernel
  change join front ((relist he).put ((concat rs prefixFields).put (x, y))) /
      2^15960 % 2^4112 = _
  have size : rs.prod = 2^15960 := by decide +kernel
  have small : join rs x < 2^15960 := by rw [← size]; exact fits rs x
  rw [join_relist, join_concat, size, Nat.add_mul_div_left _ _ (by decide +kernel),
    Nat.div_eq_of_lt small, Nat.zero_add]
  change (p.stream.val + 2^4112 * join _ y.2) % 2^4112 = _
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.stream.isLt]

private theorem stream_join (z : Prefix × Suffix) :
    join fields (parts.put z) / 2^15960 % 2^4112 = z.1.stream.val := by
  change join (front ++ tail) ((concat front tail).put
    (lowCode.put z.1, highCode.put z.2)) / 2^15960 % 2^4112 = _
  have div : 2^15960 * 2^4112 ∣ front.prod := by decide +kernel
  rw [join_concat, ← Nat.mod_mul_right_div_self, ← lowCode_join z.1,
    ← Nat.mod_mul_right_div_self]
  obtain ⟨m, e⟩ := div
  rw [e, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- This statement begins at actual bytes, conditional on public parse
success. Bytes after the stream cannot change its low digits. -/
theorem stream_at {bs : Digits octets} {s : Sig} (h : parse bs = some s) :
    join octets bs / 2^15960 % 2^4112 = s.stream.val := by
  rw [← (unique bs s).mp h]
  have e : join octets (serialize s) = join fields (wire.put s) := exactValue octets _
  rw [e]
  exact stream_join ((groupFields.thenDo valueFields).get s)

theorem capacity_bits (ws : List Nat) : (radices ws).prod = 2^ws.sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change 2^w * (radices ws).prod = _
    rw [ih, List.sum_cons, Nat.pow_add]

theorem bounds : ∀ (a b : Fin 2) (k : Fin 36),
    let ws := widths a.val b.val
    let n := ws.getD k.val 0
    111 ≤ n ∧ n ≤ 120 ∧ offset ws k.val + n = offset ws (k.val+1) ∧
      offset ws k.val + n ≤ 4112 := by decide +kernel

/-- Read the path digits from an arbitrary public stream. -/
def unpack (a b : Fin 2) (x : Fin (2^4112)) : Digits (radices (widths a.val b.val)) :=
  split _ ⟨x.val, by rw [capacity_bits, (stream a b).2]; exact x.isLt⟩

theorem unpack_exact (a b : Fin 2) (x : Fin (2^4112)) :
    join _ (unpack a b x) = x.val := exactValue _ _

private theorem subfield (x base n u v : Nat) (h : u + v ≤ n) :
    (x / 2^base % 2^n) / 2^u % 2^v = x / 2^(base+u) % 2^v := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.pow_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h), Nat.pow_add,
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, Nat.pow_add]

private theorem field_end (ws : List Nat) (k : Nat) (hk : k < ws.length) :
    offset ws k + ws.getD k 0 ≤ ws.sum := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w ws ih =>
    cases k with
    | zero => simp [offset]
    | succ k =>
      have h := ih k (Nat.lt_of_succ_lt_succ hk)
      rw [offset, List.take_succ_cons, List.sum_cons, List.getD_cons_succ,
        List.sum_cons, Nat.add_assoc]
      exact Nat.add_le_add_left h w

/-- For an arbitrary signature buffer and low-strip widths, it suffices
to identify the strip once. The verifier can then extract any selected
field without unpacking the other digits. -/
theorem extract_slot {n base : Nat} {ws : List Nat} (hlen : ws.length = 36)
    (inside : base + ws.sum ≤ n) (x : BitVec n) (d : Digits (radices ws))
    (strip : (x.extractLsb' base ws.sum).toNat = join (radices ws) d)
    {a b : Fin 2} (slot : Slot a b) :
    let k := (address slot).val
    base + offset ws k + ws.getD k 0 ≤ n ∧
      digit (radices ws) d k = some (x.extractLsb' (base + offset ws k) (ws.getD k 0)).toNat := by
  have hk : (address slot).val < ws.length := by rw [hlen]; exact (address slot).isLt
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (field_end _ _ hk) _) inside
  rw [slice_join _ _ _ hk, slice, ← strip, BitVec.extractLsb'_toNat,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    subfield _ _ _ _ _ (field_end _ _ hk)]

/-- The low bits for a local slot are obtained directly from the
little-endian bytes. The corresponding high digit is s.hi (address slot).
This proof assumes no particular data in the signature or path. -/
theorem read_slot {bs : Digits octets} {s : Sig} (h : parse bs = some s)
    {a b : Fin 2} (slot : Slot a b) :
    let ws := widths a.val b.val
    let k := (address slot).val
    digit (radices ws) (unpack a b s.stream) k =
      some (join octets bs / 2^(15960 + offset ws k) % 2^(ws.getD k 0)) := by
  dsimp only
  have hk : (address slot).val < (widths a.val b.val).length := by
    rw [(stream a b).1]
    exact (address slot).isLt
  rw [slice_join _ _ _ hk, unpack_exact, slice, ← stream_at h,
    subfield _ _ _ _ _ (bounds a b (address slot)).2.2.2]

#print axioms slice_join
#print axioms extract_slot
#print axioms bounds
#print axioms unpack_exact
#print axioms read_slot
#print axioms stream_at
end Alias29.U2752.PathSlots
