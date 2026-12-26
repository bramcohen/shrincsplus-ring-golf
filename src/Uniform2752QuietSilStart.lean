import Uniform2752QuietSil
import Uniform2752QuietStart

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): thirty-third step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
"during the first `a` steps all offsets are below `1024`, so no step is excluded; the only silent loss is the prefix that sits
on the target, which removes the whole target-start interval").
Statement first. `tl_split`: `tl z0 c t = z0 * 2^t + e` with `e < 2^t`. `tl_div`: `tl z0 c t / 2^t = z0`.
`dif_small`: for `n, m < 1024`, `dif n m = 0 ↔ n = m` and `¬ Excl (dif n m) b c` for all bits.
`dif_iff`: for `n < 2049`, `r < 2049`, `dif n T = r ↔ n = (r + T) % 2049`.
`div_eq_iff'`: `0 < Q → (n / Q = z0 ↔ z0 * Q ≤ n ∧ n < z0 * Q + Q)`.
`sil_char`: for `z0 < u`, `u * 2^a ≤ 2048`, `t ≤ a`, `n < u * 2^t`: `Sil z0 c t n ↔ n / 2^t ≠ z0`.
`cntSil_start`: for `z0 < u`, `u * 2^a = 2048`, `r < 2049`:
`cntSil z0 c u a r = startN0 (z0 * 2^a) (2^a) (tl z0 c a - z0 * 2^a) r`.
The hypotheses are jointly satisfiable (for example `u = 2048`, `a = 0`, `z0 = 0`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem tl_split (z0 : ℕ) (c : ℕ → Bool) (t : ℕ) : ∃ e, e < 2 ^ t ∧ tl z0 c t = z0 * 2 ^ t + e := by
  induction t with
  | zero => exact ⟨0, by norm_num, by simp [tl]⟩
  | succ t ih =>
    obtain ⟨e, he, h⟩ := ih
    refine ⟨2 * e + (c t).toNat, ?_, ?_⟩
    · have := toNat_le (c t)
      rw [Nat.pow_succ]
      omega
    · show 2 * tl z0 c t + (c t).toNat = _
      rw [h, Nat.pow_succ]
      ring

theorem tl_div (z0 : ℕ) (c : ℕ → Bool) (t : ℕ) : tl z0 c t / 2 ^ t = z0 := by
  obtain ⟨e, he, h⟩ := tl_split z0 c t
  have hc : z0 * 2 ^ t + e = e + z0 * 2 ^ t := Nat.add_comm _ _
  rw [h, hc, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ t), Nat.div_eq_of_lt he]
  simp

theorem dif_small (n m : ℕ) (hn : n < 1024) (hm : m < 1024) :
    (dif n m = 0 ↔ n = m) ∧ ∀ b c : Bool, ¬ Excl (dif n m) b c := by
  have e : dif n m = if m ≤ n then n - m else n + 2049 - m := by
    unfold dif
    rw [Nat.mod_eq_of_lt (by omega : n < 2049), Nat.mod_eq_of_lt (by omega : m < 2049)]
    split_ifs <;> omega
  rw [e]
  refine ⟨?_, ?_⟩
  · split_ifs <;> omega
  · intro b c
    cases b <;> cases c <;> simp only [Excl] <;> split_ifs <;> omega

theorem dif_eq_iff_aux (n τ r : ℕ) (hn : n < 2049) (hτ : τ < 2049) (hr : r < 2049) :
    (n + 2049 - τ) % 2049 = r ↔ n = (r + τ) % 2049 := by
  have m1 : (n + 2049 - τ) % 2049 = if τ ≤ n then n - τ else n + 2049 - τ := by
    split_ifs <;> omega
  have m2 : (r + τ) % 2049 = if r + τ < 2049 then r + τ else r + τ - 2049 := by
    split_ifs <;> omega
  rw [m1, m2]
  split_ifs <;> omega

theorem dif_iff (n T r : ℕ) (hn : n < 2049) (hr : r < 2049) : dif n T = r ↔ n = (r + T) % 2049 := by
  have hτ := Nat.mod_lt T (by decide : 2049 > 0)
  have e : (r + T) % 2049 = (r + T % 2049) % 2049 := by omega
  rw [e]
  unfold dif
  rw [Nat.mod_eq_of_lt hn]
  exact dif_eq_iff_aux n (T % 2049) r hn hτ hr

theorem div_eq_iff' (n Q z0 : ℕ) (hQ : 0 < Q) : n / Q = z0 ↔ (z0 * Q ≤ n ∧ n < z0 * Q + Q) := by
  constructor
  · intro h
    have h1 := Nat.div_add_mod n Q
    have h2 := Nat.mod_lt n hQ
    rw [h] at h1
    rw [Nat.mul_comm z0 Q]
    omega
  · rintro ⟨h1, h2⟩
    apply Nat.le_antisymm
    · have : n / Q < z0 + 1 := by
        rw [Nat.div_lt_iff_lt_mul hQ, Nat.add_mul, Nat.one_mul]
        exact h2
      omega
    · rw [Nat.le_div_iff_mul_le hQ]
      exact h1

theorem sil_char (z0 : ℕ) (c : ℕ → Bool) (u a : ℕ) (hz : z0 < u) (ha : u * 2 ^ a ≤ 2048) :
    ∀ t, t ≤ a → ∀ n, n < u * 2 ^ t → (Sil z0 c t n ↔ n / 2 ^ t ≠ z0) := by
  intro t
  induction t with
  | zero => intro _ n _; simp [Sil]
  | succ t ih =>
    intro hta n hn
    have hK : u * 2 ^ (t + 1) = u * 2 ^ t * 2 := by rw [Nat.pow_succ, Nat.mul_assoc]
    have hle : u * 2 ^ (t + 1) ≤ u * 2 ^ a :=
      Nat.mul_le_mul_left u (Nat.pow_le_pow_right (by norm_num) hta)
    have hpar : n / 2 < u * 2 ^ t := by omega
    obtain ⟨e, he, hT⟩ := tl_split z0 c t
    have hsm : tl z0 c t < 1024 := by
      have h1 : (z0 + 1) * 2 ^ t ≤ u * 2 ^ t := Nat.mul_le_mul_right _ hz
      have h2 : (z0 + 1) * 2 ^ t = z0 * 2 ^ t + 2 ^ t := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hpar' : n / 2 < 1024 := by omega
    have hd := dif_small (n / 2) (tl z0 c t) hpar' hsm
    have hq : n / 2 / 2 ^ t = n / 2 ^ (t + 1) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    have hdiv : tl z0 c t / 2 ^ t = z0 := tl_div z0 c t
    have ih' := ih (by omega) (n / 2) hpar
    show (Sil z0 c t (n / 2) ∧ okStep (dif (n / 2) (tl z0 c t)) (decide (n % 2 = 1)) (c t)) ↔ _
    rw [← hq]
    constructor
    · rintro ⟨h1, _⟩
      exact ih'.mp h1
    · intro h
      refine ⟨ih'.mpr h, ⟨?_, ?_⟩⟩
      · intro h0
        have h3 : n / 2 = tl z0 c t := hd.1.mp h0
        apply h
        rw [h3]
        exact hdiv
      · exact hd.2 _ _

theorem cntSil_start (z0 : ℕ) (c : ℕ → Bool) (u a r : ℕ) (hz : z0 < u) (hu : u * 2 ^ a = 2048)
    (hr : r < 2049) :
    cntSil z0 c u a r = startN0 (z0 * 2 ^ a) (2 ^ a) (tl z0 c a - z0 * 2 ^ a) r := by
  obtain ⟨e, he, hT⟩ := tl_split z0 c a
  have hcw : tl z0 c a - z0 * 2 ^ a = e := by omega
  rw [hcw]
  unfold startN0 cntSil
  rw [hu]
  obtain ⟨l, hl⟩ : ∃ l, l = (r + (z0 * 2 ^ a + e)) % 2049 := ⟨_, rfl⟩
  rw [← hl]
  have hQ : 0 < 2 ^ a := by positivity
  have hind : ∀ n ∈ range 2048,
      (if Sil z0 c a n ∧ dif n (tl z0 c a) = r then 1 else 0) =
        (if n = l ∧ (l < z0 * 2 ^ a ∨ z0 * 2 ^ a + 2 ^ a ≤ l) then 1 else 0) := by
    intro n hn
    have hn2 : n < 2048 := Finset.mem_range.mp hn
    refine if_congr ?_ rfl rfl
    have hs := sil_char z0 c u a hz (by omega) a le_rfl n (by omega)
    have hdv := div_eq_iff' n (2 ^ a) z0 hQ
    have hdd := dif_iff n (tl z0 c a) r (by omega) hr
    have e2 : (r + tl z0 c a) % 2049 = l := by rw [hl, hT]
    rw [e2] at hdd
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : n = l := hdd.mp h2
      have h4 : ¬ (n / 2 ^ a = z0) := hs.mp h1
      refine ⟨h3, ?_⟩
      have h5 : ¬ (z0 * 2 ^ a ≤ n ∧ n < z0 * 2 ^ a + 2 ^ a) := fun h => h4 (hdv.mpr h)
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨hs.mpr ?_, hdd.mpr h1⟩
      intro h
      have h5 := hdv.mp h
      omega
  rw [Finset.sum_congr rfl hind]
  by_cases hl2 : l < 2048
  · by_cases hC : (l < z0 * 2 ^ a ∨ z0 * 2 ^ a + 2 ^ a ≤ l)
    · rw [Finset.sum_eq_single l]
      · rw [if_pos ⟨rfl, hC⟩, if_pos ⟨hl2, hC⟩]
      · intro n _ hn
        rw [if_neg]
        rintro ⟨h1, _⟩
        exact hn h1
      · intro h
        exact absurd (Finset.mem_range.mpr hl2) h
    · have hz : ∀ n ∈ range 2048,
          (if n = l ∧ (l < z0 * 2 ^ a ∨ z0 * 2 ^ a + 2 ^ a ≤ l) then 1 else 0) = 0 := by
        intro n _
        rw [if_neg]
        rintro ⟨_, h2⟩
        exact hC h2
      rw [Finset.sum_eq_zero hz, if_neg]
      rintro ⟨_, h2⟩
      exact hC h2
  · have hz : ∀ n ∈ range 2048,
        (if n = l ∧ (l < z0 * 2 ^ a ∨ z0 * 2 ^ a + 2 ^ a ≤ l) then 1 else 0) = 0 := by
      intro n hn
      rw [if_neg]
      rintro ⟨h1, _⟩
      apply hl2
      rw [← h1]
      exact Finset.mem_range.mp hn
    rw [Finset.sum_eq_zero hz, if_neg]
    rintro ⟨h1, _⟩
    exact hl2 h1

#print axioms tl_split
#print axioms dif_small
#print axioms sil_char
#print axioms cntSil_start
end Short2755.Primary.RootGame.Alias29.Reentry
