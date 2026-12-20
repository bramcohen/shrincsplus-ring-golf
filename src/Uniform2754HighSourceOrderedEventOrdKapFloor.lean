import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-!
Rational FLOOR table of the K = 0 kap recursion, `Lam = Xi = 6` (judeallred-f1).  No `sorry`, no `native_decide`.
Additive, new names.  Imports Mathlib only; independent of the Site chain.

The true table is `kap_41 = 1` and, for `s = 40, 39, .., 10`, `kap_s` = the larger root `x` of

  `(x - 1) (x - k) = c k`,   `k = kap_(s+1)`,   `c = 0.094908`.

`OrdKapNumerics.kapTab6` rounds this table UP (scale `10^4`), which is the wrong side for the caps of
`OrdCertK0Cases` (`hkt` of `hcert_K0_s10`, `hcert_K0_s16`).  Here `kapF : Fin 32 -> Q` (index `i` is the date
`s = 10 + i`) is a table of multiples of `10^-12` with `kapF s <= kap_s` for every `s`, and `kapF 41 = 1`.

DIRECTION.  The step inequality proved for consecutive entries `x = kapF s`, `k = kapF (s+1)` is the SUBSOLUTION

  `(x - 1) (x - k) <= c k`                                   (`kapF_step`).

Why this is the sound direction for a lower bound.  Write `f_k(x) = (x - 1) (x - k) - c k` and `R(k)` for its
larger root.  `f_k` is an upward parabola, increasing for `x >= max(1, k)`, so `f_k(x) <= 0` puts `x` between the
two roots: `x <= R(k)`.  `R` is increasing in `k` (for `x >= 1`, `f_k(x)` is decreasing in `k`, so a larger `k`
pushes the larger root right).  By induction downward from `s = 41`: if `k = kapF (s+1) <= kap_(s+1)`, then
`kapF s <= R(kapF (s+1)) <= R(kap_(s+1)) = kap_s`.  The opposite inequality (`>=`, with `2 x >= 1 + k`) is the
supersolution of `kapTab6`; it gives `x >= R(k)`, an upper table.  Both steps of the argument are proved below as
`kapFloor_sound` (one step, any ordered field) and `kapF_le_kappa` (the whole table, against any real sequence that
satisfies the recursion with `kap_s >= max(1, kap_(s+1))`, i.e. takes the larger root).

ROUNDING.  Each entry is the largest multiple of `10^-12` that satisfies the subsolution inequality against the
entry after it, i.e. `floor(10^12 R(kapF (s+1))) / 10^12`.  It is not always `floor(10^12 kap_s)`: the rounding of
the later entries carries down, and the entries sit at most `12 * 10^-12` below the floor of the true value
(`kap_10 = 5.394903106293`, here `5.394903106281`; `kap_11 = 5.280862793262`, here `5.280862793250`).

CAPS.  The constants of `OrdCertK0Cases` are literals inside the hypotheses `hbg0`, `hkt`, not named definitions, so
they are restated here: `s = 10`: `bg = 4031 / 250000000`, `cap = 132021973 / 25000000`; `s = 16`:
`bg = 1 / 5000000`, `cap = 22925147 / 5000000`.  `kapF_cap_s10`, `kapF_cap_s16` are `kapF (s+1) + bg <= cap`.
-/
set_option Elab.async false
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-- numerators of the floor table over `10^12`, dates `s = 10 .. 41`, listed from `s = 10` -/
def kapFL : List Nat := [5394903106281, 5280862793250, 5166323858360, 5051257257657, 4935631204662, 4819410802730, 4702557612299, 4585029138461, 4466778220280, 4347752297975, 4227892526932, 4107132697778, 3985397908352, 3862602914628, 3738650061028, 3613426652032, 3486801570293, 3358620861185, 3228701872362, 3096825329339, 2962724389949, 2826069150765, 2686444079820, 2543314017204, 2395970834040, 2243445494808, 2084353800538, 1916603220972, 1736772315764, 1538578870735, 1308071420290, 1000000000000]

/-- numerator of the entry of date `s = 10 + i` -/
def kapFN (i : Fin 32) : Nat := kapFL.getD i.val 0

/-- the floor table: `kapF i <= kap_(10 + i)`, a multiple of `10^-12` -/
def kapF (i : Fin 32) : ℚ := (kapFN i : ℚ) / 10 ^ 12

/-! Integer checks, by `decide`. -/

theorem kapFN_last : kapFN (Fin.last 31) = 10 ^ 12 := by decide +kernel
theorem kapFN_ge : ∀ i : Fin 32, 10 ^ 12 ≤ kapFN i := by decide +kernel
theorem kapFN_anti : ∀ i : Fin 31, kapFN i.succ ≤ kapFN i.castSucc := by decide +kernel
/-- the subsolution step, cleared of denominators (scale `10^12`, `c = 94908 / 10^6`) -/
theorem kapFN_step : ∀ i : Fin 31,
    ((kapFN i.castSucc : Int) - 10 ^ 12) * ((kapFN i.castSucc : Int) - kapFN i.succ) * 10 ^ 6
      ≤ 94908 * (kapFN i.succ : Int) * 10 ^ 12 := by decide +kernel

/-! The same facts for the rational table. -/

/-- `kapF 41 = 1` -/
theorem kapF_last : kapF (Fin.last 31) = 1 := by
  rw [kapF, kapFN_last]; norm_num

/-- (1) `kapF s >= 1` -/
theorem kapF_ge_one (i : Fin 32) : 1 ≤ kapF i := by
  have h : ((10 ^ 12 : Nat) : ℚ) ≤ (kapFN i : ℚ) := by exact_mod_cast kapFN_ge i
  rw [kapF, le_div_iff₀ (by norm_num)]
  push_cast at h
  linarith

/-- (2) `kapF s >= kapF (s+1)` -/
theorem kapF_anti (i : Fin 31) : kapF i.succ ≤ kapF i.castSucc := by
  have h : (kapFN i.succ : ℚ) ≤ (kapFN i.castSucc : ℚ) := by exact_mod_cast kapFN_anti i
  rw [kapF, kapF]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- (3) the recursion inequality, SUBSOLUTION direction: `(x - 1) (x - k) <= c k` with `x = kapF s`,
`k = kapF (s+1)`, `c = 0.094908`.  This is the direction that makes `kapF` a lower bound; see the header. -/
theorem kapF_step (i : Fin 31) :
    (kapF i.castSucc - 1) * (kapF i.castSucc - kapF i.succ) ≤ (94908 / 1000000 : ℚ) * kapF i.succ := by
  have h : (((kapFN i.castSucc : Int) - 10 ^ 12) * ((kapFN i.castSucc : Int) - kapFN i.succ) * 10 ^ 6 : ℚ)
      ≤ 94908 * (kapFN i.succ : Int) * 10 ^ 12 := by exact_mod_cast kapFN_step i
  simp only [Int.cast_natCast] at h
  rw [kapF, kapF, ← sub_nonneg]
  have e : (94908 / 1000000 : ℚ) * ((kapFN i.succ : ℚ) / 10 ^ 12)
      - ((kapFN i.castSucc : ℚ) / 10 ^ 12 - 1) * ((kapFN i.castSucc : ℚ) / 10 ^ 12 - (kapFN i.succ : ℚ) / 10 ^ 12)
      = (94908 * (kapFN i.succ : ℚ) * 10 ^ 12
          - ((kapFN i.castSucc : ℚ) - 10 ^ 12) * ((kapFN i.castSucc : ℚ) - kapFN i.succ) * 10 ^ 6) / 10 ^ 30 := by
    ring
  rw [e]
  exact div_nonneg (sub_nonneg.2 h) (by norm_num)

/-! Soundness of the direction. -/

/-- One step: a subsolution `x` against `k <= K` lies below the larger root `y` of the equation for `K`
(`y >= 1`, `y >= K` says `y` is the larger root). -/
theorem kapFloor_sound {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] {c x k y K : α}
    (hc : 0 ≤ c) (hkK : k ≤ K) (hy1 : 1 ≤ y) (hyK : K ≤ y)
    (hx : (x - 1) * (x - k) ≤ c * k) (hy : (y - 1) * (y - K) = c * K) : x ≤ y := by
  by_contra hlt
  have hxy : 0 < x - y := sub_pos.2 (not_le.1 hlt)
  have h1 : 0 < (x - y) * (x - K) := mul_pos hxy (by linarith)
  have h2 : 0 ≤ (y - 1) * (x - y) := mul_nonneg (by linarith) hxy.le
  have h3 : 0 ≤ (x - 1) * (K - k) := mul_nonneg (by linarith) (by linarith)
  have h4 : c * k ≤ c * K := mul_le_mul_of_nonneg_left hkK hc
  nlinarith [h1, h2, h3, h4, hx, hy]

/-- The whole table: `kapF` is below any real sequence `kap` on the dates `10 .. 41` with `kap_41 = 1` that
solves the recursion by its larger root. -/
theorem kapF_le_kappa (kap : Fin 32 → ℝ) (hlast : kap (Fin.last 31) = 1)
    (h1 : ∀ i : Fin 31, 1 ≤ kap i.castSucc) (hmono : ∀ i : Fin 31, kap i.succ ≤ kap i.castSucc)
    (hrec : ∀ i : Fin 31, (kap i.castSucc - 1) * (kap i.castSucc - kap i.succ) = (94908 / 1000000 : ℝ) * kap i.succ) :
    ∀ i, ((kapF i : ℚ) : ℝ) ≤ kap i := by
  intro i
  induction i using Fin.reverseInduction with
  | last => rw [hlast, kapF_last]; norm_num
  | cast i ih =>
    refine kapFloor_sound (c := (94908 / 1000000 : ℝ)) (by norm_num) ih (h1 i) (hmono i) ?_ (hrec i)
    have h : (((kapF i.castSucc - 1) * (kapF i.castSucc - kapF i.succ) : ℚ) : ℝ)
        ≤ (((94908 / 1000000 : ℚ) * kapF i.succ : ℚ) : ℝ) := Rat.cast_le.2 (kapF_step i)
    push_cast at h
    exact h

/-! The two caps of `OrdCertK0Cases` (`hkt` of `hcert_K0_s10`, `hcert_K0_s16`): `kapF (s+1) + bg_s <= cap_s`. -/

/-- `s = 10`: `kapF 11 + 4031 / 250000000 <= 132021973 / 25000000` -/
theorem kapF_cap_s10 : kapF 1 + (4031 / 250000000 : ℚ) ≤ (132021973 / 25000000 : ℚ) := by
  have h : kapFN 1 = 5280862793250 := by decide +kernel
  rw [kapF, h]; norm_num

/-- `s = 16`: `kapF 17 + 1 / 5000000 <= 22925147 / 5000000` -/
theorem kapF_cap_s16 : kapF 7 + (1 / 5000000 : ℚ) ≤ (22925147 / 5000000 : ℚ) := by
  have h : kapFN 7 = 4585029138461 := by decide +kernel
  rw [kapF, h]; norm_num

#print axioms kapFN_last
#print axioms kapFN_ge
#print axioms kapFN_anti
#print axioms kapFN_step
#print axioms kapF_last
#print axioms kapF_ge_one
#print axioms kapF_anti
#print axioms kapF_step
#print axioms kapFloor_sound
#print axioms kapF_le_kappa
#print axioms kapF_cap_s10
#print axioms kapF_cap_s16
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
