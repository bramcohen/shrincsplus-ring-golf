/-!
Vectors packed in one number, `w` bits a field: `packR w f n` holds
`f 0, …, f (n-1)`. Fields read back while every entry is below `2^w`
(`field`); packing is linear (`packR_add`, `packR_mul`), and a sparse table
with decreasing indices packs to its lookup (`encW_eq`).
-/

namespace Uniform2752InteriorBandSievePacked

/-- `f 0 + 2^w f 1 + 2^(2w) f 2 + …`, `n` fields. -/
def packR (w : Nat) : (Nat → Nat) → Nat → Nat
  | _, 0 => 0
  | f, n + 1 => f 0 + 2 ^ w * packR w (fun s => f (s + 1)) n

/-- Field `t` of a number. -/
def fieldAt (w x t : Nat) : Nat := (x >>> (w * t)) % 2 ^ w

theorem field : ∀ (n : Nat) (w : Nat) (f : Nat → Nat), (∀ t < n, f t < 2 ^ w) →
    ∀ t < n, fieldAt w (packR w f n) t = f t
  | 0, _, _, _, t, ht => absurd ht (Nat.not_lt_zero _)
  | n + 1, w, f, hf, t, ht => by
    unfold fieldAt
    simp only [packR]
    cases t with
    | zero =>
      simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (hf 0 (by omega))
    | succ t =>
      rw [Nat.mul_succ, Nat.add_comm (w * t) w, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ w,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (hf 0 (by omega)), Nat.zero_add]
      exact field n w (fun s => f (s + 1)) (fun s hs => hf (s + 1) (by omega)) t (by omega)

theorem packR_add (w : Nat) : ∀ (n : Nat) (f g : Nat → Nat),
    packR w (fun t => f t + g t) n = packR w f n + packR w g n
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [packR]
    rw [packR_add w n (fun s => f (s + 1)) (fun s => g (s + 1)), Nat.mul_add]
    omega

theorem packR_mul (w c : Nat) : ∀ (n : Nat) (f : Nat → Nat), packR w (fun t => c * f t) n = c * packR w f n
  | 0, _ => by simp [packR]
  | n + 1, f => by
    simp only [packR]
    rw [packR_mul w c n (fun s => f (s + 1)), Nat.mul_add, Nat.mul_left_comm]

theorem packR_congr (w : Nat) : ∀ (n : Nat) (f g : Nat → Nat), (∀ t < n, f t = g t) → packR w f n = packR w g n
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [packR]
    rw [h 0 (by omega), packR_congr w n _ _ (fun t ht => h (t + 1) (by omega))]

theorem packR_zero (w : Nat) : ∀ n, packR w (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp only [packR]; rw [packR_zero w n]; rfl

/-- A single entry. -/
theorem packR_single (w c : Nat) : ∀ (n i : Nat), i < n → packR w (fun t => if t = i then c else 0) n = c * 2 ^ (w * i)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    simp only [packR]
    cases i with
    | zero =>
      simp only [if_pos rfl, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
      rw [packR_congr w n _ (fun _ => 0) (fun t _ => by simp), packR_zero]
      rfl
    | succ i =>
      rw [if_neg (by omega)]
      rw [packR_congr w n _ (fun t => if t = i then c else 0) (fun t _ => by
        by_cases h' : t = i <;> simp [h'])]
      rw [packR_single w c n i (by omega), Nat.mul_succ, Nat.pow_add, Nat.zero_add]
      rw [Nat.mul_comm (2 ^ (w * i)) (2 ^ w), ← Nat.mul_assoc, Nat.mul_comm (2 ^ w) c, Nat.mul_assoc]

/-! ## Sparse tables -/

def encW (w : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, c) :: T => c * 2 ^ (w * i) + encW w T

def look (t : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, c) :: T => if i = t then c else look t T

/-- Indices strictly decreasing and below `B`. -/
def Desc : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | B, (i, _) :: T => decide (i < B) && Desc i T

theorem look_above (t : Nat) : ∀ B T, Desc B T = true → B ≤ t → look t T = 0
  | _, [] => fun _ _ => rfl
  | B, (i, c) :: T => fun h ht => by
    simp only [Desc, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [look, if_neg (show i ≠ t by omega)]
    exact look_above t i T h.2 (by omega)

theorem encW_eq (w : Nat) : ∀ (n : Nat) (T : List (Nat × Nat)), Desc n T = true →
    encW w T = packR w (fun t => look t T) n
  | n, [] => fun _ => by simp only [encW, look]; rw [packR_zero]
  | n, (i, c) :: T => fun h => by
    simp only [Desc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hT : Desc n T = true := by
      cases T with
      | nil => rfl
      | cons y T' =>
        obtain ⟨j, d⟩ := y
        simp only [Desc, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨by omega, h.2.2⟩
    have hsplit : ∀ t < n, look t ((i, c) :: T) = (if t = i then c else 0) + look t T := by
      intro t _
      simp only [look]
      by_cases hti : t = i
      · subst hti
        rw [if_pos rfl, if_pos rfl, look_above t t T h.2 (Nat.le_refl _)]
        simp
      · rw [if_neg (Ne.symm hti), if_neg hti, Nat.zero_add]
    simp only [encW]
    rw [packR_congr w n _ _ hsplit, packR_add, packR_single w c n i h.1, encW_eq w n T hT]

/-- Packing by halves: the same number, with small intermediate sums. -/
def encB (w : Nat) : Nat → List (Nat × Nat) → Nat
  | 0, T => encW w T
  | d + 1, T => encB w d (T.take (T.length / 2)) + encB w d (T.drop (T.length / 2))

theorem encW_append (w : Nat) : ∀ A B : List (Nat × Nat), encW w (A ++ B) = encW w A + encW w B
  | [], B => by simp [encW]
  | (i, c) :: A, B => by
    simp only [List.cons_append, encW]
    rw [encW_append w A B, Nat.add_assoc]

theorem encB_eq (w : Nat) : ∀ d T, encB w d T = encW w T
  | 0, _ => rfl
  | d + 1, T => by
    simp only [encB]
    rw [encB_eq w d, encB_eq w d, ← encW_append, List.take_append_drop]

/-! ## Masks -/

/-- Fields below `k` survive a mask at `k` fields; fields above vanish. -/
theorem field_mod (w x k t : Nat) (hw : 0 < w) :
    fieldAt w (x % 2 ^ (w * k)) t = if t < k then fieldAt w x t else 0 := by
  unfold fieldAt
  have hx : x = x % 2 ^ (w * k) + 2 ^ (w * k) * (x / 2 ^ (w * k)) := (Nat.mod_add_div x _).symm
  by_cases ht : t < k
  · rw [if_pos ht]
    conv => rhs; rw [hx]
    have hk : w * k = w * t + w * (k - t) := by rw [← Nat.mul_add]; congr 1; omega
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hk, Nat.pow_add, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
    have hk2 : w * (k - t) = w + w * (k - t - 1) := by
      obtain ⟨r, hr⟩ : ∃ r, k - t = r + 1 := ⟨k - t - 1, by omega⟩
      rw [hr, Nat.mul_succ, show r + 1 - 1 = r by omega, Nat.add_comm]
    rw [hk2, Nat.pow_add, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · rw [if_neg ht, Nat.shiftRight_eq_div_pow]
    have hlt : x % 2 ^ (w * k) < 2 ^ (w * t) :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
    rw [Nat.div_eq_of_lt hlt]
    rfl

/-- A slice of `k` fields from field `s` on. -/
def sliceN (w x s k : Nat) : Nat := (x >>> (w * s)) % 2 ^ (w * k)

theorem field_slice (w x s k t : Nat) (hw : 0 < w) (ht : t < k) :
    fieldAt w (sliceN w x s k) t = fieldAt w x (s + t) := by
  unfold sliceN
  rw [field_mod w _ k t hw, if_pos ht]
  unfold fieldAt
  rw [Nat.mul_add, Nat.shiftRight_add]

end Uniform2752InteriorBandSievePacked
