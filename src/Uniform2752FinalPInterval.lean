import Uniform2754FinalPCases
import Uniform2754Signing

/-! Statement and proofs; built by the lead before landing.

Scan-point-parametric acceptance interval for checklist 2.4.1 (CandidateObligations items 1 and 15).
Every step is stated for a scan point `P` (a `DigestP.Point`, scan count `P.K`) with `Klo <= P.K <= H`, where the
upper end `H` is a PARAMETER. Nothing is welded to `K = 5713`: the endpoint checks that need the upper end are collected
in `Ends H`, `ends_5713 : Ends 5713` proves them by `decide +kernel`, and the `K = 5713` instance of every theorem is a
corollary in the same file (`*_5713`). Parallels: `Uniform2754FinalCases` (`ShortWeak`, `scaled`, `acc_pos`) and
`Uniform2754FinalWeak`, which hold at the fixed 2,754 point.

Literals that are NOT functions of `K`, kept as named constants: `Klo = 4379`, the reference point at which
`Uniform2754.Signing.acceptance` is computed (`Uniform2754Signing.lean:10`); `a0` is the acceptance at `Klo`.
`380688` (the `hd` multiplier), `6` and `28688/10000` are the constants of `ShortWeak` (`Uniform2754FinalCases.lean:29`).

Hypotheses: none beyond `Ends H` (decidable arithmetic, proved for `H = 5713` in this file). No CandidateObligations item
is assumed in this module. Joint satisfiability: `Ends 5713` is proved, so the hypotheses of every theorem are inhabited
at `H = 5713`.

PLAN OF THE NINE MODULES (single-file modules from main, one branch each, in this order; "inputs" are as read in the
source being ported and are re-checked when each file is written; every module states its steps at the parameter `H`
and gives the `K = 5713` instance as a corollary):

| # | module | statement in one line | parallels (main) | inputs |
|---|---|---|---|---|
| 1 | Uniform2752FinalPInterval | `ShortWeak P 6 (28688/10000)` for `Klo <= P.K <= H`; acceptance is `P.K / Klo * a0` | Uniform2754FinalCases, FinalWeak | `Ends H`: proved at 5713 |
| 2 | Uniform2752FinalPMarks | historical scale `<=` live scale `scaled P`; mark mean and early bound at `P` | Uniform2754FinalMarks | scale check by `decide +kernel`; rest proof |
| 3 | Uniform2752FinalPInsert | `insert_bound`, `split_dh`, `step_one`: finite-sum algebra over `Q`, no `K` | Uniform2754FinalMean | none (algebra) |
| 4 | Uniform2752FinalPMeanCap | `tighterMeanCapP`: row-table cap `<= (acc/2) * (1/2/scaled P)` at `P` | Uniform2754FinalCap | row table at `H`: proved at 5713, hypothesis for general `H` |
| 5 | Uniform2752FinalPMeanOK4 | `c * 2^127 <= 2 * (78/100)`, `cut_cap`, `hV_ok`, `combine_C` | Uniform2754FinalPMeanOK3 | numeric facts by `decide` |
| 6 | Uniform2752FinalPScan | scan `next/scan/prob/tries`; `advance`, `step`, `lower`, `once : 1 - tries <= 1/2^272` | Uniform2754FinalScan | digest-key literals (614407, 4992, 120000) kept as named constants |
| 7 | Uniform2752FinalPWeak | `smallerNew`, `two_div_le`, `early_limit` at `P` | Uniform2754FinalWeak | endpoint checks: proved at 5713, hypothesis for general `H` |
| 8 | Uniform2752FinalPTail | `tail_bound` (base `= c * 2^127` by `rfl`) | Uniform2754FinalPMeanOK3 | none |
| 9 | Uniform2752FinalPAverage | `finishMeanP`, `scaledMeanP`: finished mean at `P` | Uniform2754FinalAverage | row table at `H` (as #4) |

Import order: 1; then 2, 4, 6, 7 (each imports 1); 3; 5 (imports 1); 8 (imports 5); 9 (imports 4). -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open Final2754
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

open _root_.Uniform2754.Calls.DigestP (acceptance)

/-- The reference scan point of `Uniform2754.Signing.acceptance`. Not a function of `K`. -/
def Klo : ℕ := 4379

/-- The scan points handled uniformly: `Klo <= P.K <= H`, with the upper end `H` a parameter. -/
structure InScanH (H : ℕ) (P : _root_.Alias29.U2754.DigestP.Point) : Prop where
  lo : Klo ≤ P.K
  hi : P.K ≤ H

/-- The `K = 5713` instance of the interval. -/
abbrev InScan5713 (P : _root_.Alias29.U2754.DigestP.Point) : Prop := InScanH 5713 P

/-- The reference acceptance (the point with `K = Klo`). -/
abbrev a0 : ℚ := _root_.Uniform2754.Signing.acceptance

theorem acc_lin_gen (N q K : ℕ) :
    ((N * (q * K) : ℕ) : ℚ) / 2^256 = ((K : ℚ) / 4379) * (((N * (q * 4379) : ℕ) : ℚ) / 2^256) := by
  push_cast
  field_simp

theorem acc_lin (P : _root_.Alias29.U2754.DigestP.Point) :
    acceptance P = ((P.K:ℚ)/4379) * a0 :=
  acc_lin_gen (2^Alt131.RAW * Alt131.base * 255^12) Alt131.Q2 P.K

/-- The endpoint checks that need the upper end `H`; each is about the reference acceptance `a0` only. -/
structure Ends (H : ℕ) : Prop where
  hd : 380688 * (((H:ℚ)/4379) * a0) ≤ 6
  S : Alt131.c + (6+16)*(9*16*(1/2/(a0*2^127))/(2^40+1024)) + 1/2^344 ≤ (99/100/2^127 : ℚ)
  W : Alt131.c + Weak.ratio^94/2^128 + (((H:ℚ)/4379) * a0) * Weak.tail ≤
    (28688/10000 : ℚ)/2^127

theorem a0_pos : 0 < a0 := by decide +kernel

theorem tail_nn : 0 ≤ Weak.tail := by decide +kernel

theorem ends_5713 : Ends 5713 :=
  { hd := by decide +kernel
    S := by decide +kernel
    W := by decide +kernel }

theorem f_lo {H : ℕ} (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScanH H P) :
    1 ≤ (P.K:ℚ)/4379 := by
  have h : Klo ≤ P.K := hK.lo
  have h1 : (Klo:ℚ) ≤ P.K := by exact_mod_cast h
  have h2 : (Klo:ℚ) = 4379 := by norm_num [Klo]
  rw [le_div_iff₀ (by norm_num)]
  linarith

theorem f_hi {H : ℕ} (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScanH H P) :
    (P.K:ℚ)/4379 ≤ (H:ℚ)/4379 := by
  have h : P.K ≤ H := hK.hi
  have h1 : (P.K:ℚ) ≤ H := by exact_mod_cast h
  gcongr

theorem acc_ge {H : ℕ} (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScanH H P) :
    a0 ≤ acceptance P := by
  rw [acc_lin]
  have := f_lo P hK
  nlinarith [a0_pos]

theorem acc_le {H : ℕ} (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScanH H P) :
    acceptance P ≤ ((H:ℚ)/4379) * a0 := by
  rw [acc_lin]
  exact mul_le_mul_of_nonneg_right (f_hi P hK) a0_pos.le

theorem hd_interval {H : ℕ} (E : Ends H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P) : (6:ℚ) ≥ 380688 * acceptance P := by
  have := mul_le_mul_of_nonneg_left (acc_le P hK) (by norm_num : (0:ℚ) ≤ 380688)
  linarith [E.hd]

theorem S_interval {H : ℕ} (E : Ends H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P) :
    Alt131.c + ((6:ℚ)+16)*(9*16*(1/2/scaled P)/(2^40+1024)) + 1/2^344 ≤ (99/100/2^127 : ℚ) := by
  have ha := a0_pos
  have hle := acc_ge P hK
  have hs : 1/2/scaled P ≤ 1/2/(a0*2^127) := by
    have h0 : 0 < a0*2^127 := by positivity
    rw [div_le_div_iff₀ (scaled_pos P) h0]
    unfold scaled
    nlinarith [hle]
  have h2 : 9*16*(1/2/scaled P)/(2^40+1024) ≤ 9*16*(1/2/(a0*2^127))/(2^40+1024) := by
    gcongr
  linarith [E.S, h2]

theorem W_interval {H : ℕ} (E : Ends H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P) :
    Alt131.c + acceptance P * (Weak.ratio^94 * (1/2/scaled P) + Weak.tail) ≤
      (28688/10000 : ℚ)/2^127 := by
  have hp := acc_pos P
  have key : acceptance P * (Weak.ratio^94 * (1/2/scaled P)) = Weak.ratio^94/2^128 := by
    unfold scaled
    first
      | (field_simp; ring)
      | field_simp
  have hm := mul_le_mul_of_nonneg_right (acc_le P hK) tail_nn
  rw [mul_add, key]
  linarith [E.W, hm]

theorem shortWeak_interval {H : ℕ} (E : Ends H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P) : ShortWeak P 6 (28688/10000) :=
  { hd := hd_interval E P hK
    S := S_interval E P hK
    W := W_interval E P hK
    hB := by norm_num }

/-- The `K = 5713` instance. -/
theorem shortWeak_5713 (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan5713 P) :
    ShortWeak P 6 (28688/10000) :=
  shortWeak_interval ends_5713 P hK

#print axioms ends_5713
#print axioms acc_lin
#print axioms shortWeak_interval
#print axioms shortWeak_5713
end
end Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
