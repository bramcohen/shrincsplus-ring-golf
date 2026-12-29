import Uniform2752InteriorBandSieveShortRef
import Uniform2752InteriorBandSievePacked

/-!
`images` with a word-parallel popcount. `swar x` adds neighbouring fields
twelve times, `x ↦ (x &&& M) + ((x >>> w) &&& M)` with `w = 1, 2, …, 2048`,
so the kernel does about fifty operations on a 4096-bit number instead of
2050 steps of `popc`. `popc_swar : popc 2050 x = swar (x % 2^2050)` and
`images_fast : imagesFast ivs = images ivs`.
-/

namespace Uniform2752InteriorBandSieveImagesFast
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSievePacked

/-! ## Bits -/

def bits (x t : Nat) : Nat := x / 2 ^ t % 2

def sumR (a k : Nat) (g : Nat → Nat) : Nat := ((List.range k).map fun t => g (a + t)).sum

theorem sumR_succ (a k : Nat) (g : Nat → Nat) : sumR a (k + 1) g = g a + sumR (a + 1) k g := by
  unfold sumR
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Nat.add_zero]
  apply congrArg
  apply congrArg
  apply List.map_congr_left
  intro t _
  show g (a + (t + 1)) = g (a + 1 + t)
  rw [show a + (t + 1) = a + 1 + t by omega]

theorem sumR_add (g : Nat → Nat) : ∀ (a m k : Nat), sumR a (m + k) g = sumR a m g + sumR (a + m) k g
  | a, 0, k => by simp [sumR]
  | a, m + 1, k => by
    rw [show m + 1 + k = (m + k) + 1 by omega, sumR_succ, sumR_add g (a + 1) m k, sumR_succ,
      show a + 1 + m = a + (m + 1) by omega, Nat.add_assoc]

theorem sumR_zero (a k : Nat) (g : Nat → Nat) (h : ∀ t, a ≤ t → g t = 0) : sumR a k g = 0 := by
  unfold sumR
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [h (a + k) (by omega)]

theorem sumR_le (a k : Nat) (g : Nat → Nat) (h : ∀ t, g t ≤ 1) : sumR a k g ≤ k := by
  unfold sumR
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := h (a + k)
    omega

theorem bits_le (x t : Nat) : bits x t ≤ 1 := by
  unfold bits; have := Nat.mod_lt (x / 2 ^ t) (show 0 < 2 by decide); omega

theorem bits_big (x t : Nat) (hx : x < 2 ^ t) : bits x t = 0 := by
  unfold bits; rw [Nat.div_eq_of_lt hx]

theorem popc_zero (n : Nat) : popc 0 n = 0 := rfl

theorem popc_sum : ∀ (f x : Nat), popc f x = sumR 0 f (bits x)
  | 0, _ => rfl
  | f + 1, x => by
    rw [sumR_succ]
    show x % 2 + popc f (x / 2) = _
    rw [popc_sum f (x / 2)]
    unfold bits sumR
    congr 1
    · simp
    · apply congrArg
      apply List.map_congr_left
      intro t _
      show x / 2 / 2 ^ (0 + t) % 2 = x / 2 ^ (0 + 1 + t) % 2
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', show (0 + t).succ = 0 + 1 + t by omega]

theorem popc_split : ∀ (a b n : Nat), popc (a + b) n = popc a (n % 2 ^ a) + popc b (n / 2 ^ a)
  | 0, b, n => by simp [popc]
  | a + 1, b, n => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [popc]
    rw [popc_split a b (n / 2)]
    have h1 : n % 2 ^ (a + 1) % 2 = n % 2 := by
      rw [Nat.pow_succ, Nat.mod_mul_left_mod]
    have h2 : n % 2 ^ (a + 1) / 2 = n / 2 % 2 ^ a := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    have h3 : n / 2 / 2 ^ a = n / 2 ^ (a + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [h1, h2, h3, Nat.add_assoc]

/-! ## Fields and masks -/

theorem land_split (W a b c d : Nat) (ha : a < 2 ^ W) (hc : c < 2 ^ W) :
    (a + 2 ^ W * b) &&& (c + 2 ^ W * d) = (a &&& c) + 2 ^ W * (b &&& d) := by
  rw [Nat.add_comm a, Nat.add_comm c, Nat.add_comm (a &&& c)]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add b ha, Nat.testBit_two_pow_mul_add d hc,
    Nat.testBit_two_pow_mul_add (b &&& d) (Nat.and_lt_two_pow a hc)]
  split <;> simp [Nat.testBit_and]

theorem land_packR (W : Nat) : ∀ (n : Nat) (g h : Nat → Nat), (∀ t, g t < 2 ^ W) → (∀ t, h t < 2 ^ W) →
    packR W g n &&& packR W h n = packR W (fun t => g t &&& h t) n
  | 0, _, _, _, _ => by simp [packR]
  | n + 1, g, h, hg, hh => by
    simp only [packR]
    rw [land_split W _ _ _ _ (hg 0) (hh 0),
      land_packR W n _ _ (fun t => hg (t + 1)) (fun t => hh (t + 1))]

theorem packR_regroup (w : Nat) : ∀ (n : Nat) (f : Nat → Nat),
    packR w f (2 * n) = packR (2 * w) (fun s => f (2 * s) + 2 ^ w * f (2 * s + 1)) n
  | 0, _ => rfl
  | n + 1, f => by
    have h := packR_regroup w n (fun s => f (s + 2))
    have e1 : packR w f (2 * (n + 1)) =
        f 0 + 2 ^ w * (f 1 + 2 ^ w * packR w (fun s => f (s + 2)) (2 * n)) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]; rfl
    have e2 : packR (2 * w) (fun s => f (2 * s) + 2 ^ w * f (2 * s + 1)) (n + 1) =
        (f 0 + 2 ^ w * f 1) + 2 ^ (2 * w) *
          packR (2 * w) (fun s => (fun s => f (s + 2)) (2 * s) + 2 ^ w * (fun s => f (s + 2)) (2 * s + 1)) n := rfl
    rw [e1, e2, ← h, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, show w + w = 2 * w by omega, Nat.add_assoc]

theorem packR_shift (w : Nat) (f : Nat → Nat) (n : Nat) (h0 : f 0 < 2 ^ w) :
    packR w f (n + 1) >>> w = packR w (fun t => f (t + 1)) n := by
  simp only [packR]
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt h0,
    Nat.zero_add]

theorem packR_last_zero (w : Nat) : ∀ (n : Nat) (f : Nat → Nat), f n = 0 → packR w f (n + 1) = packR w f n
  | 0, f, h => by simp [packR, h]
  | n + 1, f, h => by
    show f 0 + 2 ^ w * packR w (fun s => f (s + 1)) (n + 1) = f 0 + 2 ^ w * packR w (fun s => f (s + 1)) n
    rw [packR_last_zero w n (fun s => f (s + 1)) h]

/-- One level: fields of width `w` into pair sums of width `2w`. -/
def lvl (w M x : Nat) : Nat := (x &&& M) + ((x >>> w) &&& M)

theorem lvl_spec (w n : Nat) (f : Nat → Nat) (hf : ∀ t, f t < 2 ^ w) (hz : f (2 * n) = 0) :
    lvl w (packR (2 * w) (fun _ => 2 ^ w - 1) n) (packR w f (2 * n)) =
      packR (2 * w) (fun s => f (2 * s) + f (2 * s + 1)) n := by
  unfold lvl
  have hW : ∀ a b, a < 2 ^ w → b < 2 ^ w → a + 2 ^ w * b < 2 ^ (2 * w) := by
    intro a b ha hb
    rw [show 2 * w = w + w by omega, Nat.pow_add]
    have : 2 ^ w * b ≤ 2 ^ w * (2 ^ w - 1) := Nat.mul_le_mul_left _ (by omega)
    have : 2 ^ w * (2 ^ w - 1) + 2 ^ w = 2 ^ w * 2 ^ w := by
      rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))]
    omega
  have hm : ∀ _ : Nat, 2 ^ w - 1 < 2 ^ (2 * w) := fun _ =>
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : packR w f (2 * n) >>> w = packR w (fun t => f (t + 1)) (2 * n) := by
    cases n with
    | zero => simp [packR]
    | succ n =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, packR_shift w f _ (hf 0),
        packR_last_zero w (2 * n + 1) (fun t => f (t + 1)) (by
          show f (2 * n + 1 + 1) = 0
          rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]; exact hz)]
  rw [hs, packR_regroup w n f, packR_regroup w n (fun t => f (t + 1)),
    land_packR (2 * w) n (fun s => f (2 * s) + 2 ^ w * f (2 * s + 1)) (fun _ => 2 ^ w - 1)
      (fun s => hW _ _ (hf _) (hf _)) hm,
    land_packR (2 * w) n (fun s => f (2 * s + 1) + 2 ^ w * f (2 * s + 1 + 1)) (fun _ => 2 ^ w - 1)
      (fun s => hW _ _ (hf _) (hf _)) hm,
    ← packR_add]
  apply packR_congr
  intro s _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf _), Nat.mod_eq_of_lt (hf _)]

/-! ## Twelve levels -/

/-- The masks: low `2^k` bits of each `2^(k+1)`-bit field of a 4096-bit number. -/
def maskOf (k : Nat) : Nat := packR (2 * 2 ^ k) (fun _ => 2 ^ 2 ^ k - 1) (2 ^ (11 - k))

def swarUp : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => lvl (2 ^ k) (maskOf k) (swarUp k x)

def swar (x : Nat) : Nat := swarUp 12 x

/-- Sums of `2^k` consecutive bits. -/
def S (x k s : Nat) : Nat := sumR (s * 2 ^ k) (2 ^ k) (bits x)

theorem packR_fields1 : ∀ (n x : Nat), x < 2 ^ n → packR 1 (bits x) n = x
  | 0, x, h => by simp at h; simp [packR, h]
  | n + 1, x, h => by
    simp only [packR]
    have hs : ∀ s, bits x (s + 1) = bits (x / 2) s := by
      intro s; unfold bits; rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    rw [packR_congr 1 n _ _ (fun s _ => hs s), packR_fields1 n (x / 2) (by
      apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_succ']; exact h)]
    unfold bits
    simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one]
    exact Nat.mod_add_div x 2

theorem S_step (x k s : Nat) : S x (k + 1) s = S x k (2 * s) + S x k (2 * s + 1) := by
  unfold S
  have e1 : (2 * s) * 2 ^ k = s * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl
  have e2 : (2 * s + 1) * 2 ^ k = s * 2 ^ (k + 1) + 2 ^ k := by rw [Nat.add_mul, Nat.one_mul, e1]
  rw [e1, e2, Nat.pow_succ, show 2 ^ k * 2 = 2 ^ k + 2 ^ k by omega, sumR_add]

theorem S_lt (x k s : Nat) : S x k s < 2 ^ 2 ^ k :=
  Nat.lt_of_le_of_lt (sumR_le _ _ _ (bits_le x)) (Nat.lt_two_pow_self)

theorem S_zero (x k s : Nat) (hx : x < 2 ^ 4096) (hk : k ≤ 12) (hs : 2 ^ (12 - k) ≤ s) : S x k s = 0 := by
  unfold S
  apply sumR_zero
  intro t ht
  apply bits_big
  apply Nat.lt_of_lt_of_le hx
  apply Nat.pow_le_pow_right (by decide)
  have h1 : 2 ^ (12 - k) * 2 ^ k = 4096 := by
    rw [← Nat.pow_add, show 12 - k + k = 12 by omega]
  have h2 : 2 ^ (12 - k) * 2 ^ k ≤ s * 2 ^ k := Nat.mul_le_mul_right _ hs
  omega

theorem swarUp_spec (x : Nat) (hx : x < 2 ^ 4096) : ∀ k, k ≤ 12 → swarUp k x = packR (2 ^ k) (S x k) (2 ^ (12 - k))
  | 0, _ => by
    simp only [swarUp, Nat.pow_zero, Nat.sub_zero]
    rw [packR_congr 1 _ (S x 0) (bits x) (fun t _ => by simp [S, sumR]), packR_fields1 _ x hx]
  | k + 1, hk => by
    simp only [swarUp]
    rw [swarUp_spec x hx k (by omega)]
    have h2 : 2 ^ (12 - k) = 2 * 2 ^ (12 - (k + 1)) := by
      rw [show 12 - k = (12 - (k + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [h2]
    unfold maskOf
    rw [show 11 - k = 12 - (k + 1) by omega, lvl_spec (2 ^ k) _ (S x k) (S_lt x k) (S_zero x k _ hx (by omega)
      (Nat.le_of_eq h2)), Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
    apply packR_congr
    intro s _
    rw [S_step]

theorem swar_eq (x : Nat) (hx : x < 2 ^ 4096) : swar x = sumR 0 4096 (bits x) := by
  unfold swar
  rw [swarUp_spec x hx 12 (by decide), show 12 - 12 = 0 from rfl, Nat.pow_zero]
  show S x 12 0 + 2 ^ 2 ^ 12 * 0 = _
  rw [Nat.mul_zero, Nat.add_zero]
  unfold S
  rw [Nat.zero_mul, show (2 : Nat) ^ 12 = 4096 from rfl]

theorem popc_swar (x : Nat) : popc 2050 x = swar (x % 2 ^ 2050) := by
  have hlt : x % 2 ^ 2050 < 2 ^ 2050 := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have h1 : popc 2050 x = popc 2050 (x % 2 ^ 2050) := by
    have h := popc_split 2050 0 x
    rw [Nat.add_zero] at h
    rw [h, popc_zero, Nat.add_zero]
  rw [h1, swar_eq _ (Nat.lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))), popc_sum,
    show (4096 : Nat) = 2050 + 2046 from rfl, sumR_add,
    sumR_zero (0 + 2050) 2046 _ (fun t ht => bits_big _ _
      (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))), Nat.add_zero]

def imagesFast (ivs : List (Nat × Nat)) : List Nat :=
  (List.range 5).map fun k => swar (ivs.foldl (fun z iv => z ||| block iv.1 iv.2 (k + 2)) 0 % 2 ^ 2050)

theorem images_fast (ivs : List (Nat × Nat)) : imagesFast ivs = images ivs := by
  unfold imagesFast images
  apply List.map_congr_left
  intro k _
  rw [show RES + 1 = 2050 from rfl, popc_swar]

end Uniform2752InteriorBandSieveImagesFast
