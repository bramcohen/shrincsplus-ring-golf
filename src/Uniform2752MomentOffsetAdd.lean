import Alias29Moment

/-!
Statement and proofs; built by the lead before landing.

Adapted from Uniform2752MomentOffset.measuredOffset (on main), itself adapted from
Alias29Moment.measured (Alias29Moment.lean:13-43); namespace
Short2755.Primary.RootGame.Alias29 (with `open Moment`).
Changes against measuredOffset: `f` and `hf` are replaced by data `A : ℚ` and the additive
hypothesis `hA : diagonal μ (lit b x)/(4*(b/2^127)) ≤ A` (the diagonal term exactly as
`exactBill` (MomentMean.lean:16) states it). `lo`, `hi`, `v`, `est`, `q`, `e`, `f1` are
copied unchanged. `f2` and `f3` are replaced by: `r : 0 ≤ ev rest` (copied from
measuredOffsetFull, the nn argument), and `f3 : (b/d-1)*diag' ≤ (b/d-1)*A` from
`mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ((one_le_div hd).mpr hdb))` (this is where `hdb` is
used). The closing `linarith` uses: diag/(4(d/2^127)) = diag' + (b/d-1)*diag' (from `f1`),
exactBill (diag' + ev rest = ev bill/2^127), `r` (ev rest >= 0, needed to drop `rest`), `f3`.
Conclusion:
  ev mx ≤ Alt131.c + (ev bill + z + shift d m)/2^127 + (b/d - 1)*A + ev other.

Theorems: measuredOffsetAdd (parameters of measuredOffset with `f hf` replaced by `A hA`);
measuredOffsetAdd_self (A := the diagonal itself, no hA).
Literals: 2^127, 10^6 and Alt131.c stay as in `measured`; nothing depends on a scan point.

Hypotheses (named): hb, hd, hdb : d ≤ b, hA (additive diagonal bound), nn, hm, joint, h.
The multiplicative `hf` of measuredOffset (hence hF') is gone (A26): it is false when all mass
is on loads <= 2b (rest = 0, bill > 0), and Mixture.covers gives no lower bound on rest.
5713 status of hA: (a) A := diag' is trivially satisfiable (measuredOffsetAdd_self); (b) with
A = r*F*L/(10^6*2^127) it is the consumer's data; the integrand cut(b,x)^2/(4b) is nonnegative, but
Mixture.covers only bounds the value of the fee and the mean of each block, so a per-block bound on the
value of the clipped square is still needed; (c) not discharged in this module.

Joint satisfiability: 0 < d ≤ b is satisfiable (d = b); hA holds with A := the diagonal itself,
so the hypotheses are jointly satisfiable.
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

/-- `measuredOffset` with the multiplicative `hf` replaced by an additive diagonal bound. -/
theorem measuredOffsetAdd (b d : ℚ) (hb : 0 < b) (hd : 0 < d) (hdb : d ≤ b) (A : ℚ)
    (hA : diagonal μ (lit b x)/(4*(b/2^127)) ≤ A)
    (nn : ∀ j i, 0 ≤ x j i) (m : ℚ)
    (hm : μ.ev (sumAt x) ≤ m)
    (joint : pairs μ (lit b x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit b x)))^2)
    (mx other : I → ℚ) (z : ℚ)
    (h : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i) :
    μ.ev mx ≤ Alt131.c + (μ.ev (bill b x) + z + shift d m)/2^127 +
      (b/d - 1) * A + μ.ev other := by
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
  have r : 0 ≤ μ.ev (Moment.rest b x) := by
    apply sum_nonneg
    intro i _
    exact mul_nonneg (μ.pos i)
      (sum_nonneg fun j _ => div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (by norm_num))
  have f3 : (b/d - 1) * (diagonal μ (lit b x)/(4*(b/2^127))) ≤ (b/d - 1) * A :=
    mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ((one_le_div hd).mpr hdb))
  simp only [add_div] at q e ⊢
  linarith only [q, exactBill μ b x hb, e, f1, r, f3]

/-- `A` := the diagonal term itself: no additive hypothesis. -/
theorem measuredOffsetAdd_self (b d : ℚ) (hb : 0 < b) (hd : 0 < d) (hdb : d ≤ b)
    (nn : ∀ j i, 0 ≤ x j i) (m : ℚ)
    (hm : μ.ev (sumAt x) ≤ m)
    (joint : pairs μ (lit b x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit b x)))^2)
    (mx other : I → ℚ) (z : ℚ)
    (h : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i) :
    μ.ev mx ≤ Alt131.c + (μ.ev (bill b x) + z + shift d m)/2^127 +
      (b/d - 1) * (diagonal μ (lit b x)/(4*(b/2^127))) + μ.ev other :=
  measuredOffsetAdd μ x b d hb hd hdb _ le_rfl nn m hm joint mx other z h

#print axioms measuredOffsetAdd
#print axioms measuredOffsetAdd_self
end
end Short2755.Primary.RootGame.Alias29
