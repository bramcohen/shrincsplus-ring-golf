import SignLogCapMomentFresh2752
import Uniform2752LowTables0Root
import Uniform2752LowTables1Root
import Uniform2752LowTables2Root
import Uniform2752ReuseGeo

/-! # Ideal HT0/HT1/HT2 root-certificate search bounds (`SignerHTPrice2752.md`, `CERT.3.2.6`)

Proves unconditionally (0 premises) the ideal root geometric-offer search moment bounds for
all three lower HT trees (`HT0`, `HT1`, `HT2`) directly from:
* `Alias29PortGeo.{geo_tilt, geo_mono, geo_lin, geo_pT, sv_le}`,
* `Alias29PortJoint.sv_anti`,
* `Uniform2754ChainServiceNewJoint.checkBill_ok`,
* `Alias29.SearchCost.{zS_rate, root_pay}`,
* `Uniform2752LowTables{0,1,2}Root.{root, fee, childL, childR}`, and
* `Uniform2752.SignSheet15.blockRate_pow_le_priceQ`.

Each theorem bounds `R^setup * geo x O (fun t => R^t * F t)` by
`(ordinaryPrice s : ℝ) * ((CountScreen.data s.val).multiplier : ℝ) / 10^10` for
`s = 1 (HT0)`, `s = 2 (HT1)`, and `s = 3 (HT2)`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest Alias29.SearchCost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp ShrincsGolfCandidate.Match.Pair
open Uniform2753.Service.Fee.Ordinary
open Uniform2752.ChildRepair
open Uniform2752.SignSheet15 (priceQ ordinaryPrice blockRate_pow_le_priceQ)
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

private theorem blockRate_eq_signing_rate :
    blockRate BUDGET_SIGN = Alias29.Signing.rate 3744996 := rfl

private theorem sv_zero_zero (R : Type) [Fintype R] [DecidableEq R] (y : ℝ) :
    sv R y 0 0 = 1 := by
  unfold sv
  have hcnt : ∀ p : (Fin 0 → R) × (Fin 0 → R), cnt p.1 p.2 = 0 := fun p => by
    unfold cnt
    simp
  simp only [hcnt, pow_zero, Fintype.expect_const]

/-- General ideal HT root search bound (`SignerHTPrice2752.md` §"From geometric offers to the
root certificate"): connects `checkBill`, `Mon A`, `Mon D`, and `fee` directly to
`(priceQ (setup + n) : ℝ) * (mult : ℝ) / 10^10`. -/
theorem ht_root_ideal_bound {J : Bill} {A D : List ℕ} {O setup n mult : ℕ}
    (hchk : checkBill 18446798701602677371 Uniform2752.ChildRepair.zn J A D = true)
    (hA : Mon A) (hD : Mon D)
    (hn : n < 2 ^ 16)
    (hsum : setup + n < 2 ^ 33)
    (hfee : (J.R + (2 ^ 40 + 1)) * 10 ^ 10 ≤ pwL 18446798701602677371 16 n * mult)
    (F : ℕ → ℝ) (hF0 : ∀ t, 0 ≤ F t)
    (hF_tel : ∀ t, F t ≤
      cost (blockRate BUDGET_SIGN) A D 0 +
        ∑ s ∈ range (2 * J.C),
          pT (Fin (J.b + 1)) ((s + 1) / 2) (s / 2) t *
            (cost (blockRate BUDGET_SIGN) A D (s + 1) -
             cost (blockRate BUDGET_SIGN) A D s)) :
    blockRate BUDGET_SIGN ^ setup *
      geo ((J.B : ℝ) / Tt) O (fun t => blockRate BUDGET_SIGN ^ t * F t) ≤
    (priceQ (setup + n) : ℝ) * (mult : ℝ) / 10 ^ 10 := by
  let z : ℝ := blockRate BUDGET_SIGN
  let x : ℝ := (J.B : ℝ) / Tt
  let y : ℝ := 1 - (1 - x) * z
  have hz1 : 1 ≤ z := blockRate_one _
  have hz0 : 0 ≤ z := zero_le_one.trans hz1
  have hza : ((18446798701602677371 : ℕ) : ℝ) ≤ z * S := by
    rw [show z = Alias29.Signing.rate 3744996 from blockRate_eq_signing_rate]
    exact zS_rate.2
  have hzn : z * S ≤ (Uniform2752.ChildRepair.zn : ℝ) := by
    rw [show z = Alias29.Signing.rate 3744996 from blockRate_eq_signing_rate]
    exact zS_rate.1
  have hok : J.ok 18446798701602677371 Uniform2752.ChildRepair.zn = true := by
    unfold checkBill at hchk
    exact (Bool.and_eq_true_iff.mp hchk).1
  have hgood := J.good hok hz1 hza hzn rfl rfl
  have hy0 : 0 < y := hgood.y0
  have hy1 : y ≤ 1 := hgood.y1
  have hx1 : x ≤ 1 := hgood.x1
  have hx0 : 0 ≤ x := by unfold x; positivity
  let P : ℕ → ℝ := fun s => sv (Fin (J.b + 1)) y ((s + 1) / 2) (s / 2)
  have hP0 : P 0 ≤ 1 := by
    change sv (Fin (J.b + 1)) y 0 0 ≤ 1
    rw [sv_zero_zero]
  have hP_anti : ∀ s t, s ≤ t → P t ≤ P s := fun s t hst =>
    sv_anti hy0.le hy1 (by omega) (by omega)
  have hP_le : ∀ s, 0 < s / 2 → P s ≤ svF y (J.b + 1) ((s + 1) / 2) (s / 2) := fun s hs => by
    have hcard : ((J.b + 1 : ℕ) : ℝ) = Fintype.card (Fin (J.b + 1)) := by simp
    exact sv_le hy0.le hy1 ((s + 1) / 2) (s / 2) hs hcard
  have hbill := checkBill_ok hchk hz1 hza hzn rfl rfl hA hD hP0 hP_anti hP_le
  have hC := hbill.1
  have hbill_le := hbill.2
  have hcost_diff : ∀ s ∈ range (2 * J.C), 0 ≤ cost z A D (s + 1) - cost z A D s :=
    fun s hs => sub_nonneg.mpr (cost_mono hz1 hA hD hC.1 hC.2 s (mem_range.mp hs))
  have hgeo_tel : geo y O F ≤
      cost z A D 0 + ∑ s ∈ range (2 * J.C), P s * (cost z A D (s + 1) - cost z A D s) := by
    calc
      geo y O F
          ≤ geo y O (fun t => cost z A D 0 + ∑ s ∈ range (2 * J.C),
              pT (Fin (J.b + 1)) ((s + 1) / 2) (s / 2) t *
                (cost z A D (s + 1) - cost z A D s)) :=
            geo_mono hy0.le hy1 O (fun t _ => hF_tel t)
      _ = cost z A D 0 + ∑ s ∈ range (2 * J.C),
            geo y O (pT (Fin (J.b + 1)) ((s + 1) / 2) (s / 2)) *
              (cost z A D (s + 1) - cost z A D s) :=
            geo_lin y (cost z A D 0) (range (2 * J.C)) _ O _
      _ ≤ cost z A D 0 + ∑ s ∈ range (2 * J.C),
            P s * (cost z A D (s + 1) - cost z A D s) := by
            refine add_le_add_left (Finset.sum_le_sum fun s hs => ?_) _
            exact mul_le_mul_of_nonneg_right
              (geo_pT hy1 ((s + 1) / 2) (s / 2) O) (hcost_diff s hs)
  have htilt : geo x O (fun t => z ^ t * F t) ≤ (J.R : ℝ) / S := by
    have h1 := geo_tilt hx1 hz1 (show y = 1 - (1 - x) * z from rfl) hy0 O F hF0
    have hcoef : 0 ≤ x * z / y := div_nonneg (mul_nonneg hx0 hz0) hy0.le
    exact (h1.trans (mul_le_mul_of_nonneg_left hgeo_tel hcoef)).trans hbill_le
  have hpay : (J.R : ℝ) / S ≤ (mult : ℝ) / 10 ^ 10 * z ^ n := by
    have hp := root_pay hz0 hza hn hfee
    have hm0 : (0 : ℝ) ≤ ((2 ^ 40 + 1 : ℕ) : ℝ) / S := by positivity
    linarith
  have hpow : z ^ (setup + n) ≤ (priceQ (setup + n) : ℝ) := blockRate_pow_le_priceQ hsum
  calc
    z ^ setup * geo x O (fun t => z ^ t * F t)
        ≤ z ^ setup * ((mult : ℝ) / 10 ^ 10 * z ^ n) :=
          mul_le_mul_of_nonneg_left (htilt.trans hpay) (pow_nonneg hz0 _)
    _ = z ^ (setup + n) * (mult : ℝ) / 10 ^ 10 := by rw [pow_add]; ring
    _ ≤ (priceQ (setup + n) : ℝ) * (mult : ℝ) / 10 ^ 10 := by
          gcongr

/-- **HT0 ideal root search bound (`7.8.5.5.1.4`, 0 premises)**:
`R^570411 * geo x_1 O (fun t => R^t * F t) ≤ ordinaryPrice 1 * mult_1 / 10^10`. -/
theorem ht0_root_ideal_bound (O : ℕ) (F : ℕ → ℝ) (hF0 : ∀ t, 0 ≤ F t)
    (hF_tel : ∀ t, F t ≤
      cost (blockRate BUDGET_SIGN) Low2752T0.c8.table Low2752T0.c8.table 0 +
        ∑ s ∈ range (2 * Low2752T0.J.C),
          pT (Fin (Low2752T0.J.b + 1)) ((s + 1) / 2) (s / 2) t *
            (cost (blockRate BUDGET_SIGN) Low2752T0.c8.table Low2752T0.c8.table (s + 1) -
             cost (blockRate BUDGET_SIGN) Low2752T0.c8.table Low2752T0.c8.table s)) :
    blockRate BUDGET_SIGN ^ 570411 *
      geo ((Low2752T0.J.B : ℝ) / Tt) O (fun t => blockRate BUDGET_SIGN ^ t * F t) ≤
    (ordinaryPrice 1 : ℝ) * ((Uniform2752.CountScreen.data 1).multiplier : ℝ) / 10 ^ 10 := by
  have hz1 : 1 ≤ blockRate BUDGET_SIGN := blockRate_one _
  have hzn : blockRate BUDGET_SIGN * S ≤ (Uniform2752.ChildRepair.zn : ℝ) := by
    rw [blockRate_eq_signing_rate]; exact zS_rate.1
  have htab := Low2752T0.childL (blockRate BUDGET_SIGN) hz1 hzn
  exact ht_root_ideal_bound (setup := 570411) (n := 46327) (mult := 11974504509)
    Low2752T0.root htab.1.1 htab.1.1 (by decide) (by decide) Low2752T0.fee F hF0 hF_tel

/-- **HT1 ideal root search bound (`7.8.5.5.1.4`, 0 premises)**:
`R^917683 * geo x_2 O (fun t => R^t * F t) ≤ ordinaryPrice 2 * mult_2 / 10^10`. -/
theorem ht1_root_ideal_bound (O : ℕ) (F : ℕ → ℝ) (hF0 : ∀ t, 0 ≤ F t)
    (hF_tel : ∀ t, F t ≤
      cost (blockRate BUDGET_SIGN) Low2752T1.c9.table Low2752T1.c16.table 0 +
        ∑ s ∈ range (2 * Low2752T1.J.C),
          pT (Fin (Low2752T1.J.b + 1)) ((s + 1) / 2) (s / 2) t *
            (cost (blockRate BUDGET_SIGN) Low2752T1.c9.table Low2752T1.c16.table (s + 1) -
             cost (blockRate BUDGET_SIGN) Low2752T1.c9.table Low2752T1.c16.table s)) :
    blockRate BUDGET_SIGN ^ 917683 *
      geo ((Low2752T1.J.B : ℝ) / Tt) O (fun t => blockRate BUDGET_SIGN ^ t * F t) ≤
    (ordinaryPrice 2 : ℝ) * ((Uniform2752.CountScreen.data 2).multiplier : ℝ) / 10 ^ 10 := by
  have hz1 : 1 ≤ blockRate BUDGET_SIGN := blockRate_one _
  have hzn : blockRate BUDGET_SIGN * S ≤ (Uniform2752.ChildRepair.zn : ℝ) := by
    rw [blockRate_eq_signing_rate]; exact zS_rate.1
  have htabL := Low2752T1.childL (blockRate BUDGET_SIGN) hz1 hzn
  have htabR := Low2752T1.childR (blockRate BUDGET_SIGN) hz1 hzn
  exact ht_root_ideal_bound (setup := 917683) (n := 52775) (mult := 11976707271)
    Low2752T1.root htabL.1.1 htabR.1.1 (by decide) (by decide) Low2752T1.fee F hF0 hF_tel

/-- **HT2 ideal root search bound (`7.8.5.5.1.4`, 0 premises)**:
`R^570411 * geo x_3 O (fun t => R^t * F t) ≤ ordinaryPrice 3 * mult_3 / 10^10`. -/
theorem ht2_root_ideal_bound (O : ℕ) (F : ℕ → ℝ) (hF0 : ∀ t, 0 ≤ F t)
    (hF_tel : ∀ t, F t ≤
      cost (blockRate BUDGET_SIGN) Low2752T2.c8.table Low2752T2.c8.table 0 +
        ∑ s ∈ range (2 * Low2752T2.J.C),
          pT (Fin (Low2752T2.J.b + 1)) ((s + 1) / 2) (s / 2) t *
            (cost (blockRate BUDGET_SIGN) Low2752T2.c8.table Low2752T2.c8.table (s + 1) -
             cost (blockRate BUDGET_SIGN) Low2752T2.c8.table Low2752T2.c8.table s)) :
    blockRate BUDGET_SIGN ^ 570411 *
      geo ((Low2752T2.J.B : ℝ) / Tt) O (fun t => blockRate BUDGET_SIGN ^ t * F t) ≤
    (ordinaryPrice 3 : ℝ) * ((Uniform2752.CountScreen.data 3).multiplier : ℝ) / 10 ^ 10 := by
  have hz1 : 1 ≤ blockRate BUDGET_SIGN := blockRate_one _
  have hzn : blockRate BUDGET_SIGN * S ≤ (Uniform2752.ChildRepair.zn : ℝ) := by
    rw [blockRate_eq_signing_rate]; exact zS_rate.1
  have htab := Low2752T2.childL (blockRate BUDGET_SIGN) hz1 hzn
  exact ht_root_ideal_bound (setup := 570411) (n := 47325) (mult := 11963683173)
    Low2752T2.root htab.1.1 htab.1.1 (by decide) (by decide) Low2752T2.fee F hF0 hF_tel

#print axioms ht_root_ideal_bound
#print axioms ht0_root_ideal_bound
#print axioms ht1_root_ideal_bound
#print axioms ht2_root_ideal_bound

/-- Unconditional `Salt.step` root bound for `HT0` (0 premises, discharging `hF_tel` via
`Uniform2752.ChildRepair.stepEq` and `Uniform2752.Reuse.Ordinary.discrete`). -/
theorem ht0_salt_step_bound (O : ℕ) :
    blockRate BUDGET_SIGN ^ 570411 *
      geo ((Low2752T0.J.B : ℝ) / Tt) O (fun t => blockRate BUDGET_SIGN ^ t *
        Uniform2752.Salt.step (blockRate BUDGET_SIGN) (Low2752T0.J.b + 1) Low2752T0.J.C
          (ordinate Low2752T0.c8.table) (ordinate Low2752T0.c8.table) t) ≤
    (ordinaryPrice 1 : ℝ) * ((Uniform2752.CountScreen.data 1).multiplier : ℝ) / 10 ^ 10 := by
  have hz1 : 1 ≤ blockRate BUDGET_SIGN := blockRate_one _
  have hzn : blockRate BUDGET_SIGN * S ≤ (Uniform2752.ChildRepair.zn : ℝ) := by
    rw [blockRate_eq_signing_rate]; exact zS_rate.1
  have htab := Low2752T0.childL (blockRate BUDGET_SIGN) hz1 hzn
  have hC : Low2752T0.J.C < Low2752T0.c8.table.length := by
    have h1 := (Bool.and_eq_true_iff.mp Low2752T0.root).2
    have h2 := (Bool.and_eq_true_iff.mp h1).1
    have h3 := (Bool.and_eq_true_iff.mp h2).1
    exact Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h3).1
  refine ht0_root_ideal_bound O _ (fun t => ?_) (fun t => ?_)
  · rw [stepEq]
    exact Finset.expect_nonneg fun _ _ => by unfold cost; positivity
  · rw [stepEq]
    exact Uniform2752.Reuse.Ordinary.discrete (cost (blockRate BUDGET_SIGN)
      Low2752T0.c8.table Low2752T0.c8.table) t (cost_mono hz1 htab.1.1 htab.1.1 hC hC)

/-- Unconditional `Salt.step` root bound for `HT1` (0 premises). -/
theorem ht1_salt_step_bound (O : ℕ) :
    blockRate BUDGET_SIGN ^ 917683 *
      geo ((Low2752T1.J.B : ℝ) / Tt) O (fun t => blockRate BUDGET_SIGN ^ t *
        Uniform2752.Salt.step (blockRate BUDGET_SIGN) (Low2752T1.J.b + 1) Low2752T1.J.C
          (ordinate Low2752T1.c9.table) (ordinate Low2752T1.c16.table) t) ≤
    (ordinaryPrice 2 : ℝ) * ((Uniform2752.CountScreen.data 2).multiplier : ℝ) / 10 ^ 10 := by
  have hz1 : 1 ≤ blockRate BUDGET_SIGN := blockRate_one _
  have hzn : blockRate BUDGET_SIGN * S ≤ (Uniform2752.ChildRepair.zn : ℝ) := by
    rw [blockRate_eq_signing_rate]; exact zS_rate.1
  have htabL := Low2752T1.childL (blockRate BUDGET_SIGN) hz1 hzn
  have htabR := Low2752T1.childR (blockRate BUDGET_SIGN) hz1 hzn
  have hCL : Low2752T1.J.C < Low2752T1.c9.table.length := by
    have h1 := (Bool.and_eq_true_iff.mp Low2752T1.root).2
    have h2 := (Bool.and_eq_true_iff.mp h1).1
    have h3 := (Bool.and_eq_true_iff.mp h2).1
    exact Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h3).1
  have hCR : Low2752T1.J.C < Low2752T1.c16.table.length := by
    have h1 := (Bool.and_eq_true_iff.mp Low2752T1.root).2
    have h2 := (Bool.and_eq_true_iff.mp h1).1
    have h3 := (Bool.and_eq_true_iff.mp h2).1
    exact Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h3).2
  refine ht1_root_ideal_bound O _ (fun t => ?_) (fun t => ?_)
  · rw [stepEq]
    exact Finset.expect_nonneg fun _ _ => by unfold cost; positivity
  · rw [stepEq]
    exact Uniform2752.Reuse.Ordinary.discrete (cost (blockRate BUDGET_SIGN)
      Low2752T1.c9.table Low2752T1.c16.table) t (cost_mono hz1 htabL.1.1 htabR.1.1 hCL hCR)

/-- Unconditional `Salt.step` root bound for `HT2` (0 premises). -/
theorem ht2_salt_step_bound (O : ℕ) :
    blockRate BUDGET_SIGN ^ 570411 *
      geo ((Low2752T2.J.B : ℝ) / Tt) O (fun t => blockRate BUDGET_SIGN ^ t *
        Uniform2752.Salt.step (blockRate BUDGET_SIGN) (Low2752T2.J.b + 1) Low2752T2.J.C
          (ordinate Low2752T2.c8.table) (ordinate Low2752T2.c8.table) t) ≤
    (ordinaryPrice 3 : ℝ) * ((Uniform2752.CountScreen.data 3).multiplier : ℝ) / 10 ^ 10 := by
  have hz1 : 1 ≤ blockRate BUDGET_SIGN := blockRate_one _
  have hzn : blockRate BUDGET_SIGN * S ≤ (Uniform2752.ChildRepair.zn : ℝ) := by
    rw [blockRate_eq_signing_rate]; exact zS_rate.1
  have htab := Low2752T2.childL (blockRate BUDGET_SIGN) hz1 hzn
  have hC : Low2752T2.J.C < Low2752T2.c8.table.length := by
    have h1 := (Bool.and_eq_true_iff.mp Low2752T2.root).2
    have h2 := (Bool.and_eq_true_iff.mp h1).1
    have h3 := (Bool.and_eq_true_iff.mp h2).1
    exact Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h3).1
  refine ht2_root_ideal_bound O _ (fun t => ?_) (fun t => ?_)
  · rw [stepEq]
    exact Finset.expect_nonneg fun _ _ => by unfold cost; positivity
  · rw [stepEq]
    exact Uniform2752.Reuse.Ordinary.discrete (cost (blockRate BUDGET_SIGN)
      Low2752T2.c8.table Low2752T2.c8.table) t (cost_mono hz1 htab.1.1 htab.1.1 hC hC)

#print axioms ht0_salt_step_bound
#print axioms ht1_salt_step_bound
#print axioms ht2_salt_step_bound

end
end Alias29.U2752.LogCap.Price
