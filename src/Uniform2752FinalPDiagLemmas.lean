import Uniform2752FinalPDiagDischarge
import Alias29Allocation
import MomentPrice

/-! Statement and proofs; built by the lead before landing.

Statement first. Uniform lemmas for the per-cell obligation `cellDiag` (steps B, C, E of the plan for the Product cell (6,16)); none of them mentions a
cell, a table or the point. With `Moment.cut b x = min x (2b)`, `Moment.fee b x = x - cut b x + (cut b x)^2/(4b)` and
`diagAt b v = (cut b v)^2/(4b)` (Uniform2752FinalPDiagDischarge), all in namespace `Draw2754P.DiagLemmas`:

B (pointwise and splitting):
* `diagAt_le_fee (b v : Q) : diagAt b v <= Moment.fee b v`;
* `fee_zero {x} (hx : 0 <= x) : Moment.fee 0 x = x`;
* `fee_split {J} [Fintype J] {Th} (hTh : 0 < Th) (th z : J -> Q) (hth : forall j, 0 <= th j) (hz : forall j, 0 <= z j)
  (hs : sum j, th j <= Th) : Moment.fee Th (sum j, z j) <= sum j, Moment.fee (th j) (z j)` (from `Alias29.paths` with `p j = th j / Th`,
  `y j = Moment.cut (th j) (z j)`).
C (monotone and convex in the threshold):
* `fee_le_self {b x} (hb : 0 <= b) (hx : 0 <= x) : Moment.fee b x <= x`;
* `fee_antitone {b b' x} (hb : 0 <= b) (hbb : b <= b') (hx : 0 <= x) : Moment.fee b' x <= Moment.fee b x`;
* `fee_secant {t1 t2 a b z} (h1 : 0 < t1) (h2 : 0 < t2) (ha : 0 <= a) (hb : 0 <= b) (hab : a + b = 1) (hz : 0 <= z) :
  Moment.fee (a*t1 + b*t2) z <= a * Moment.fee t1 z + b * Moment.fee t2 z`.
E (root envelope):
* `diagAt_le_half {b v} (hb : 0 < b) (hv : 0 <= v) : diagAt b v <= v/2`;
* `diagAt_le_env {b l Z} (hb : 0 < b) (hl : 0 < l) (hl1 : l <= 1) (hZ : 0 <= Z) : diagAt b Z <= Moment.fee (l*b) Z / (2 - l)`
  (the generator takes `l = 2^(-d)`, `0 <= d <= 15`; instantiate).

New module (no old counterpart in the earlier work): written against `Moment.optimalAt` (MomentPrice) for C and `Alias29.paths`
(Alias29Allocation) for B, in the style of `Alias29.quoteGrid` (Alias29Clip) for the secant. Joint satisfiability: all hypotheses are
nonnegativity and ordering conditions on rationals, satisfiable at `b = 1`, `l = 1/2`, `Z = 1`. Nothing here depends on the 5713 status
of any table; these are closed lemmas.
-/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.DiagLemmas
open Finset
noncomputable section
set_option maxHeartbeats 3000000

theorem diagAt_le_fee (b v : ℚ) : diagAt b v ≤ Moment.fee b v := by
  have h : Moment.cut b v ≤ v := min_le_left _ _
  unfold diagAt Moment.fee
  linarith

theorem fee_zero {x : ℚ} (hx : 0 ≤ x) : Moment.fee 0 x = x := by
  simp [Moment.fee, Moment.cut, min_eq_right hx]

theorem fee_le_self {b x : ℚ} (hb : 0 ≤ b) (hx : 0 ≤ x) : Moment.fee b x ≤ x := by
  rcases hb.eq_or_lt with h | h
  · rw [← h, fee_zero hx]
  · have := Moment.optimalAt h hx
    simpa using this

theorem fee_antitone {b b' x : ℚ} (hb : 0 ≤ b) (hbb : b ≤ b') (hx : 0 ≤ x) :
    Moment.fee b' x ≤ Moment.fee b x := by
  rcases hb.eq_or_lt with h | h
  · rw [← h, fee_zero hx]
    exact fee_le_self (hb.trans hbb) hx
  · have hb' : 0 < b' := h.trans_le hbb
    have hy : Moment.cut b x ≤ x := min_le_left _ _
    have m := Moment.optimalAt hb' hy
    have q : (Moment.cut b x)^2/(4*b') ≤ (Moment.cut b x)^2/(4*b) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have e : Moment.fee b x = x - Moment.cut b x + (Moment.cut b x)^2/(4*b) := rfl
    rw [e]
    linarith

theorem cauchy_sq {t1 t2 y1 y2 a b : ℚ} (h1 : 0 < t1) (h2 : 0 < t2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < a*t1 + b*t2) :
    (a*y1 + b*y2)^2/(a*t1 + b*t2) ≤ a*(y1^2/t1) + b*(y2^2/t2) := by
  obtain ⟨s1, rfl⟩ : ∃ s, y1 = t1*s := ⟨y1/t1, by field_simp⟩
  obtain ⟨s2, rfl⟩ : ∃ s, y2 = t2*s := ⟨y2/t2, by field_simp⟩
  rw [div_le_iff₀ ht]
  have e1 : (t1*s1)^2/t1 = t1*s1^2 := by field_simp
  have e2 : (t2*s2)^2/t2 = t2*s2^2 := by field_simp
  rw [e1, e2]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha h1.le) (mul_nonneg hb h2.le)) (sq_nonneg (s1 - s2))]

theorem fee_secant {t1 t2 a b z : ℚ} (h1 : 0 < t1) (h2 : 0 < t2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hz : 0 ≤ z) :
    Moment.fee (a*t1 + b*t2) z ≤ a * Moment.fee t1 z + b * Moment.fee t2 z := by
  have hm : 0 < min t1 t2 := lt_min h1 h2
  have m1 := mul_le_mul_of_nonneg_left (min_le_left t1 t2) ha
  have m2 := mul_le_mul_of_nonneg_left (min_le_right t1 t2) hb
  have m3 : a * min t1 t2 + b * min t1 t2 = min t1 t2 := by rw [← add_mul, hab, one_mul]
  have ht : 0 < a*t1 + b*t2 := by linarith
  have y1 : Moment.cut t1 z ≤ z := min_le_left _ _
  have y2 : Moment.cut t2 z ≤ z := min_le_left _ _
  have hy : a * Moment.cut t1 z + b * Moment.cut t2 z ≤ z := by
    nlinarith [mul_le_mul_of_nonneg_left y1 ha, mul_le_mul_of_nonneg_left y2 hb]
  have m := Moment.optimalAt ht hy
  have c := cauchy_sq (y1 := Moment.cut t1 z) (y2 := Moment.cut t2 z) h1 h2 ha hb ht
  have k0 : (a * Moment.cut t1 z + b * Moment.cut t2 z)^2/(4*(a*t1 + b*t2)) =
      ((a * Moment.cut t1 z + b * Moment.cut t2 z)^2/(a*t1 + b*t2))/4 := by field_simp
  have k1 : (Moment.cut t1 z)^2/(4*t1) = ((Moment.cut t1 z)^2/t1)/4 := by field_simp
  have k2 : (Moment.cut t2 z)^2/(4*t2) = ((Moment.cut t2 z)^2/t2)/4 := by field_simp
  have lin : z - (a * Moment.cut t1 z + b * Moment.cut t2 z) =
      a * (z - Moment.cut t1 z) + b * (z - Moment.cut t2 z) := by
    have : z = a*z + b*z := by rw [← add_mul, hab, one_mul]
    linarith
  have f1 : Moment.fee t1 z = z - Moment.cut t1 z + (Moment.cut t1 z)^2/(4*t1) := rfl
  have f2 : Moment.fee t2 z = z - Moment.cut t2 z + (Moment.cut t2 z)^2/(4*t2) := rfl
  rw [f1, f2, k1, k2]
  rw [k0] at m
  linarith [m, c, lin]

theorem fee_split {J : Type} [Fintype J] {Th : ℚ} (hTh : 0 < Th) (th z : J → ℚ)
    (hth : ∀ j, 0 ≤ th j) (hz : ∀ j, 0 ≤ z j) (hs : ∑ j, th j ≤ Th) :
    Moment.fee Th (∑ j, z j) ≤ ∑ j, Moment.fee (th j) (z j) := by
  have p := _root_.Short2755.Primary.RootGame.Alias29.paths hTh z (fun j => Moment.cut (th j) (z j))
    (fun j => th j / Th) (∑ j, z j) (fun j => div_nonneg (hth j) hTh.le)
    (fun j h => by
      have h0 : th j = 0 := by
        rcases div_eq_zero_iff.mp h with h | h
        · exact h
        · exact absurd h hTh.ne'
      simp [Moment.cut, h0, min_eq_right (hz j)])
    (by rw [← sum_div]; exact (div_le_one hTh).mpr hs)
    (sum_le_sum fun j _ => min_le_left _ _)
  have e : ∀ j, z j - Moment.cut (th j) (z j) + (Moment.cut (th j) (z j))^2/(th j / Th)/(4*Th) =
      Moment.fee (th j) (z j) := by
    intro j
    unfold Moment.fee
    by_cases h0 : th j = 0
    · simp [Moment.cut, h0, min_eq_right (hz j)]
    · have hT := hTh.ne'
      field_simp
  simp only [e] at p
  linarith

theorem diagAt_le_half {b v : ℚ} (hb : 0 < b) (hv : 0 ≤ v) : diagAt b v ≤ v/2 := by
  have c0 : 0 ≤ Moment.cut b v := le_min hv (by linarith)
  have c1 : Moment.cut b v ≤ 2*b := min_le_right _ _
  have c2 : Moment.cut b v ≤ v := min_le_left _ _
  unfold diagAt
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left c1 c0]

theorem diagAt_le_env {b l Z : ℚ} (hb : 0 < b) (hl : 0 < l) (hl1 : l ≤ 1) (hZ : 0 ≤ Z) :
    diagAt b Z ≤ Moment.fee (l*b) Z / (2 - l) := by
  have h2 : 0 < 2 - l := by linarith
  have hlb : 0 < l*b := mul_pos hl hb
  have hlb2 : l*b ≤ b := by nlinarith
  rw [le_div_iff₀ h2]
  by_cases c1 : Z ≤ 2*(l*b)
  · have cb : Moment.cut b Z = Z := min_eq_left (by nlinarith)
    have cl : Moment.cut (l*b) Z = Z := min_eq_left c1
    unfold diagAt Moment.fee
    rw [cb, cl]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : Z - Z + Z^2/(4*(l*b)) = Z^2/(4*(l*b)) := by ring
    rw [this, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg Z) (mul_nonneg hb.le (sq_nonneg (1 - l)))]
  · push_neg at c1
    have cl : Moment.cut (l*b) Z = 2*(l*b) := min_eq_right c1.le
    have fl : Moment.fee (l*b) Z = Z - l*b := by
      unfold Moment.fee
      rw [cl]
      field_simp
      ring
    rw [fl]
    by_cases c2 : Z ≤ 2*b
    · have cb : Moment.cut b Z = Z := min_eq_left c2
      unfold diagAt
      rw [cb, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h : (Z - 2*b) * ((2 - l)*Z - 2*l*b) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (by nlinarith [mul_nonneg (sub_nonneg.mpr hl1) hZ])
      nlinarith [h]
    · push_neg at c2
      have cb : Moment.cut b Z = 2*b := min_eq_right c2.le
      unfold diagAt
      rw [cb]
      have : (2*b)^2/(4*b) = b := by field_simp; ring
      rw [this]
      nlinarith

#print axioms diagAt_le_fee
#print axioms fee_zero
#print axioms fee_le_self
#print axioms fee_antitone
#print axioms fee_secant
#print axioms fee_split
#print axioms diagAt_le_half
#print axioms diagAt_le_env
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.DiagLemmas
