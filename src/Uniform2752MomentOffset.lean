import Alias29Moment

/-!
Statement and proofs; built by the lead before landing.

Adapted from Alias29Moment.measured (Alias29Moment.lean:13-43); namespace
Short2755.Primary.RootGame.Alias29 (the namespace of `measured`, with `open Moment`).
Changes: a new explicit offset `d` (the majorize offset) separate from the clip `b`;
`est` uses the offset `d/2^127` instead of `b/2^127`; `q` and `e` use `4*(d/2^127)` and
`Moment.shift d m` in place of `b`; the closing `linarith` gets three more facts
(diag/(4(d/2^127)) = (b/d)*diag/(4(b/2^127)); `exactBill` times `b/d`; and
0 ≤ (b/d-1)*(ev rest - (1-f)*ev bill/2^127)). `lo`, `hi`, `v` are copied unchanged
(they only involve the clip `b`).
`rest` is `Moment.rest` (MomentMean.lean:12), the mass above the clip 2*b; `exactBill`
(MomentMean.lean:16) reads diag/(4(b/2^127)) + ev rest = ev bill/2^127.

Theorems:
  measuredOffset: hypotheses hb : 0 < b, hd : 0 < d, hdb : d ≤ b, hf : (1-f)*ev bill/2^127 ≤ ev rest,
    plus the original nn, hm, joint, h; conclusion
    ev mx ≤ c + ((1 + f*(b/d-1))*ev bill + z + shift d m)/2^127 + ev other.
  measuredOffsetFull: the case f = 1, no `hf`; conclusion with factor b/d on ev bill.
For d = b and any f the conclusion of measuredOffset is that of `measured` (shift b m).
Literals: 2^127, 10^6 and Alt131.c stay as in `measured`; nothing depends on a scan point.

Joint satisfiability: 0 < d ≤ b is satisfiable (d = b), any f in [0,1] works, and hf holds
for f = 1 because ev rest ≥ 0 (proved below), so the hypotheses are jointly satisfiable.
-/
namespace Short2755.Primary.RootGame.Alias29
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (μ : Law I) (x : J → I → ℚ)

/-- `measured` with the majorize offset `d` separate from the clip `b`. -/
theorem measuredOffset (b d : ℚ) (hb : 0 < b) (hd : 0 < d) (hdb : d ≤ b) (f : ℚ)
    (hf : (1 - f) * μ.ev (bill b x) / 2^127 ≤ μ.ev (Moment.rest b x))
    (nn : ∀ j i, 0 ≤ x j i) (m : ℚ)
    (hm : μ.ev (sumAt x) ≤ m)
    (joint : pairs μ (lit b x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit b x)))^2)
    (mx other : I → ℚ) (z : ℚ)
    (h : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i) :
    μ.ev mx ≤ Alt131.c +
      ((1 + f*(b/d - 1)) * μ.ev (bill b x) + z + shift d m)/2^127 + μ.ev other := by
  have lo : 0 ≤ μ.ev (sumAt (lit b x)) := by
    apply sum_nonneg
    intro i _
    exact mul_nonneg (μ.pos i)
      (sum_nonneg fun j _ => div_nonneg (le_min (nn j i) (by positivity)) (by norm_num))
  have hi : μ.ev (sumAt (lit b x)) ≤ m/2^127 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hm (by norm_num : (0:ℚ) ≤ 2^127))
    rw [←RootGame.div]
    apply RootGame.mono
    intro i
    simp only [sumAt,Moment.lit,←sum_div]
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => min_le_left _ _) (by norm_num)
  have v := varianceBound μ (lit b x) _ _ lo hi le_rfl joint
  have est := majorize μ mx _ _ Alt131.c (d/2^127) _ (by positivity) hi (cover b x mx other z h)
  rw [RootGame.add, RootGame.add, RootGame.const] at est
  apply est.trans
  have q := div_le_div_of_nonneg_right (add_le_add_left v ((m/2^127-Alt131.c+d/2^127)^2))
    (by positivity : (0:ℚ) ≤ 4*(d/2^127))
  have e : ((m/2^127-Alt131.c+d/2^127)^2 + (m/2^127)^2/10^6)/(4*(d/2^127)) =
      shift d m/2^127 := by
    unfold Moment.shift base
    field_simp
    ring
  have f1 : diagonal μ (lit b x)/(4*(d/2^127)) =
      (b/d) * (diagonal μ (lit b x)/(4*(b/2^127))) := by
    field_simp
  have f2 : (b/d) * (diagonal μ (lit b x)/(4*(b/2^127)) + μ.ev (Moment.rest b x)) =
      (b/d) * (μ.ev (bill b x)/2^127) := by
    rw [exactBill μ b x hb]
  have f3 : 0 ≤ (b/d - 1) * (μ.ev (Moment.rest b x) - (1 - f) * μ.ev (bill b x) / 2^127) :=
    mul_nonneg (sub_nonneg.mpr ((one_le_div hd).mpr hdb)) (sub_nonneg.mpr hf)
  simp only [add_div] at q e ⊢
  linarith only [q, exactBill μ b x hb, e, f1, f2, f3]

/-- The case `f = 1`: no hypothesis `hf`, the bill is multiplied by `b/d`. -/
theorem measuredOffsetFull (b d : ℚ) (hb : 0 < b) (hd : 0 < d) (hdb : d ≤ b)
    (nn : ∀ j i, 0 ≤ x j i) (m : ℚ)
    (hm : μ.ev (sumAt x) ≤ m)
    (joint : pairs μ (lit b x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit b x)))^2)
    (mx other : I → ℚ) (z : ℚ)
    (h : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i) :
    μ.ev mx ≤ Alt131.c + ((b/d) * μ.ev (bill b x) + z + shift d m)/2^127 + μ.ev other := by
  have r : 0 ≤ μ.ev (Moment.rest b x) := by
    apply sum_nonneg
    intro i _
    exact mul_nonneg (μ.pos i)
      (sum_nonneg fun j _ => div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (by norm_num))
  have hf : (1 - (1:ℚ)) * μ.ev (bill b x) / 2^127 ≤ μ.ev (Moment.rest b x) := by
    rw [sub_self, zero_mul, zero_div]
    exact r
  have k := measuredOffset μ x b d hb hd hdb 1 hf nn m hm joint mx other z h
  rw [show (1:ℚ) + 1*(b/d - 1) = b/d by ring] at k
  exact k

#print axioms measuredOffset
#print axioms measuredOffsetFull
end
end Short2755.Primary.RootGame.Alias29
