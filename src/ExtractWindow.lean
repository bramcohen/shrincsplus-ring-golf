import Mathlib.Tactic

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the value of the two words the image's `extract` produces
(unpack step 3, the arithmetic half; `ExtractRun.extract_run` is the machine half).
Statement first: for the three doublewords `lo, mid, hi : BitVec 64` of the strip at the 8-aligned
address and the bit offset `o = a &&& 63` (`o.toNat < 64`),
`win lo mid hi o` is `(lo, mid)` if `o = 0`, else
`((lo >>> o) ||| (mid <<< (0 - o)), (mid >>> o) ||| (hi <<< (0 - o)))` (shift amounts mod 64, as the
machine takes them), and `win_value`: its two words are the 128-bit window of the strip at the bit
offset, `w1 + 2^64 w2 = ((lo + 2^64 mid + 2^128 hi) / 2^o) % 2^128`.
Supporting: `window_nat` (the identity on naturals with `p = 2^o`, `q = 2^(64-o)`) and `or_add`
(an or of disjoint pieces is the sum).
The hypotheses are jointly satisfiable: any three doublewords and `o = 5`. -/

namespace Alias29.U2752.ExtractWindow
set_option autoImplicit false

theorem or_add (a c m : ℕ) (ha : a < 2 ^ m) : a ||| c * 2 ^ m = a + c * 2 ^ m := by
  first
    | (have h := Nat.shiftLeft_add_eq_or_of_lt ha c
       rw [Nat.shiftLeft_eq] at h
       rw [Nat.or_comm, ← h, Nat.add_comm])
    | (have h := Nat.add_shiftLeft_eq_or_of_lt ha c
       rw [Nat.shiftLeft_eq] at h
       rw [← h])

theorem window_nat (p q lo mid hi : ℕ) (hp : 0 < p) (hq : 0 < q) (hlo : lo < p * q)
    (hmid : mid < p * q) :
    (lo / p + (mid % p) * q) + (p * q) * (mid / p + (hi % p) * q) =
      ((lo + (p * q) * mid + (p * q) * (p * q) * hi) / p) % ((p * q) * (p * q)) := by
  obtain ⟨u, r0, hr0, hlo'⟩ : ∃ u r0, r0 < p ∧ lo = p * u + r0 :=
    ⟨lo / p, lo % p, Nat.mod_lt _ hp, (Nat.div_add_mod lo p).symm⟩
  obtain ⟨m1, m0, hm0, hmid'⟩ : ∃ m1 m0, m0 < p ∧ mid = p * m1 + m0 :=
    ⟨mid / p, mid % p, Nat.mod_lt _ hp, (Nat.div_add_mod mid p).symm⟩
  obtain ⟨h1, h0, hh0, hhi'⟩ : ∃ h1 h0, h0 < p ∧ hi = p * h1 + h0 :=
    ⟨hi / p, hi % p, Nat.mod_lt _ hp, (Nat.div_add_mod hi p).symm⟩
  have e1 : lo / p = u := by
    rw [hlo', Nat.mul_add_div hp, Nat.div_eq_of_lt hr0, Nat.add_zero]
  have e2 : mid / p = m1 := by
    rw [hmid', Nat.mul_add_div hp, Nat.div_eq_of_lt hm0, Nat.add_zero]
  have e3 : mid % p = m0 := by
    rw [hmid', Nat.mul_add_mod, Nat.mod_eq_of_lt hm0]
  have e4 : hi % p = h0 := by
    rw [hhi', Nat.mul_add_mod, Nat.mod_eq_of_lt hh0]
  rw [e1, e2, e3, e4]
  have hu : u < q := by
    by_contra h
    push_neg at h
    have : p * q ≤ p * u := Nat.mul_le_mul_left p h
    omega
  have hm1 : m1 < q := by
    by_contra h
    push_neg at h
    have : p * q ≤ p * m1 := Nat.mul_le_mul_left p h
    omega
  set Y := u + m0 * q + (p * q) * m1 + (p * q) * (h0 * q) + (p * q) * (p * q) * h1 with hY
  have hT : lo + (p * q) * mid + (p * q) * (p * q) * hi = r0 + p * Y := by
    rw [hlo', hmid', hhi', hY]
    ring
  have hdiv : (lo + (p * q) * mid + (p * q) * (p * q) * hi) / p = Y := by
    rw [hT, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr0, Nat.zero_add]
  rw [hdiv, hY]
  have hA : u + m0 * q < p * q := by
    have h1' : m0 * q + q ≤ p * q := by
      have : (m0 + 1) * q ≤ p * q := Nat.mul_le_mul_right q hm0
      linarith
    omega
  have hB : m1 + h0 * q < p * q := by
    have h1' : h0 * q + q ≤ p * q := by
      have : (h0 + 1) * q ≤ p * q := Nat.mul_le_mul_right q hh0
      linarith
    omega
  have hX : (u + m0 * q) + (p * q) * (m1 + h0 * q) < (p * q) * (p * q) := by
    have : (p * q) * (m1 + h0 * q + 1) ≤ (p * q) * (p * q) := Nat.mul_le_mul_left _ hB
    nlinarith
  have hsplit : u + m0 * q + (p * q) * m1 + (p * q) * (h0 * q) + (p * q) * (p * q) * h1 =
      ((u + m0 * q) + (p * q) * (m1 + h0 * q)) + (p * q) * (p * q) * h1 := by ring
  rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX]
  ring

def win (lo mid hi o : BitVec 64) : BitVec 64 × BitVec 64 :=
  if o = 0#64 then (lo, mid) else
    ((lo >>> (o.toNat % 64)) ||| (mid <<< ((0#64 - o).toNat % 64)),
     (mid >>> (o.toNat % 64)) ||| (hi <<< ((0#64 - o).toNat % 64)))

theorem sub_mod (o : BitVec 64) (h1 : o ≠ 0#64) (h2 : o.toNat < 64) :
    (0#64 - o).toNat % 64 = 64 - o.toNat := by
  have hpos : 0 < o.toNat := by
    rcases Nat.eq_zero_or_pos o.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h1
    · exact h
  rw [BitVec.toNat_sub]
  have h0 : (0#64).toNat = 0 := rfl
  rw [h0]
  omega

theorem win_value (lo mid hi o : BitVec 64) (ho : o.toNat < 64) :
    (win lo mid hi o).1.toNat + 2 ^ 64 * (win lo mid hi o).2.toNat =
      ((lo.toNat + 2 ^ 64 * mid.toNat + 2 ^ 128 * hi.toNat) / 2 ^ o.toNat) % 2 ^ 128 := by
  by_cases h0 : o = 0#64
  · subst h0
    simp only [win, if_true]
    have h : (0#64).toNat = 0 := rfl
    have hmid := mid.isLt
    have hlo := lo.isLt
    have h128 : (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
    rw [h, pow_zero, Nat.div_one, h128]
    have e : lo.toNat + 2 ^ 64 * mid.toNat + 2 ^ 64 * 2 ^ 64 * hi.toNat =
        (lo.toNat + 2 ^ 64 * mid.toNat) + (2 ^ 64 * 2 ^ 64) * hi.toNat := by ring
    have hb : 2 ^ 64 * (mid.toNat + 1) ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_left _ hmid
    rw [Nat.mul_succ] at hb
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · simp only [win, if_neg h0]
    have hn := sub_mod o h0 ho
    have hpos : 0 < o.toNat := by
      rcases Nat.eq_zero_or_pos o.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
      · exact h
    set n := o.toNat with hn'
    rw [hn, Nat.mod_eq_of_lt ho]
    have hpq : 2 ^ n * 2 ^ (64 - n) = 2 ^ 64 := by
      rw [← pow_add]; congr 1; omega
    have t1 : ∀ x : BitVec 64, (x >>> n).toNat = x.toNat / 2 ^ n := by
      intro x; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have t2 : ∀ x : BitVec 64, (x <<< (64 - n)).toNat = (x.toNat % 2 ^ n) * 2 ^ (64 - n) := by
      intro x
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hpq, Nat.mul_mod_mul_right]
    have lt1 : ∀ x : BitVec 64, x.toNat / 2 ^ n < 2 ^ (64 - n) := by
      intro x
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_add]
      have : 64 - n + n = 64 := by omega
      rw [this]; exact x.isLt
    have lt2 : ∀ x : BitVec 64, (x.toNat % 2 ^ n) * 2 ^ (64 - n) < 2 ^ 64 := by
      intro x
      rw [← hpq]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)
    have o1 : ∀ x y : BitVec 64, ((x >>> n) ||| (y <<< (64 - n))).toNat =
        x.toNat / 2 ^ n + (y.toNat % 2 ^ n) * 2 ^ (64 - n) := by
      intro x y
      rw [BitVec.toNat_or, t1, t2, Nat.or_comm]
      rw [Nat.or_comm, or_add _ _ _ (lt1 x)]
      ring
    rw [o1, o1]
    have key := window_nat (2 ^ n) (2 ^ (64 - n)) lo.toNat mid.toNat hi.toNat (by positivity)
      (by positivity) (by rw [hpq]; exact lo.isLt) (by rw [hpq]; exact mid.isLt)
    rw [hpq] at key
    have h128 : (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
    rw [h128]
    exact key

#print axioms or_add
#print axioms window_nat
#print axioms win_value
end Alias29.U2752.ExtractWindow
