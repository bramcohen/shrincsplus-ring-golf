import Init

/-! SourceOldAge2752.md. -/
namespace RetainPacked2752.AgeRows
set_option autoImplicit false
set_option maxHeartbeats 1000000
def pack (L : Nat) (xs : List Nat) := xs.foldr (fun d v => d + L*v) 0

def clip (L m w : Nat) := w % L^m + L^m * ((w / L^m) % (L-1))

theorem residue (L : Nat) (xs : List Nat) (fit : xs.sum < L-1) :
    pack L xs % (L-1) = xs.sum := by
  induction xs with
  | nil => simp [pack]
  | cons d xs ih =>
    rw [List.sum_cons] at fit ⊢
    have e : d + L * pack L xs =
        d + pack L xs + (L-1) * pack L xs := by
      have h : 1 + (L-1) = L := by omega
      rw [Nat.add_assoc]
      exact congrArg (d + ·) (show L * pack L xs = _ from by
        conv => lhs; arg 1; rw [← h]
        rw [Nat.add_mul,Nat.one_mul])
    change (d + L * pack L xs) % (L-1) = _
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mod, ih (by omega),
      Nat.mod_eq_of_lt (show d < L-1 by omega), Nat.mod_eq_of_lt fit]

theorem clip_eq (L m : Nat) (xs : List Nat) (fit : xs.sum < L-1)
    (hm : m ≤ xs.length) :
    clip L m (pack L xs) = pack L (xs.take m ++ [(xs.drop m).sum]) := by
  induction m generalizing xs with
  | zero => simp only [clip, Nat.pow_zero, Nat.mod_one, Nat.div_one, residue L xs fit,
      List.take_zero, List.drop_zero, List.nil_append, Nat.one_mul, Nat.zero_add]
            simp [pack]
  | succ m ih =>
    cases xs with
    | nil => simp at hm
    | cons d xs =>
      rw [List.sum_cons] at fit
      have hd : d < L := by omega
      have h : pack L (d::xs) / L = pack L xs := by
        change (d + L * pack L xs) / L = _
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
      have g : pack L (d::xs) % L = d := by
        change (d + L * pack L xs) % L = _
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
      rw [List.length_cons] at hm
      rw [List.take_succ_cons,List.drop_succ_cons,List.cons_append]
      change _ = d + L * pack L (xs.take m ++ [(xs.drop m).sum])
      rw [← ih xs (by omega) (by omega), clip, clip, Nat.pow_succ', Nat.mod_mul,
        g, h, ← Nat.div_div_eq_div_mul, h, Nat.add_assoc, Nat.mul_assoc, Nat.left_distrib]

#print axioms pack
#print axioms clip
#print axioms residue
#print axioms clip_eq
end RetainPacked2752.AgeRows
