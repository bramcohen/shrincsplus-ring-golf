import SignLogCapMomentFlow2752
import Uniform2752ScreenCensus
import Uniform2752SignPriceCore

/-! The numeric fifteen-level sheet for the existing capped signing flow.
See docs/reduction/SignSheetPort2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest Uniform2752.CountScreen Uniform2752.SignPriceCore
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 500000

/-- Acceptance probability `α` at `K = 5713` (`2^81 · 39 · 135 · 255^15 · 16773 · 5713 / 2^256`). -/
def accept2752 : ℚ :=
  ((2 ^ 81 * 39 * 135 * 255 ^ 15 * 16773 * 5713 : ℕ) : ℚ) / (S256 : ℚ)

/-- Width law `ρ` for `w ∈ {16, 32, 64}`. -/
def widthWeight : Fin 3 → ℚ
  | ⟨0, _⟩ => 745 / 1044
  | ⟨1, _⟩ => 943 / 3393
  | ⟨2, _⟩ => 115 / 13572

def widthBlocks : Fin 3 → ℕ
  | ⟨0, _⟩ => 811372
  | ⟨1, _⟩ => 828683
  | ⟨2, _⟩ => 852862

/-- Mean width price `z = ∑_w ρ_w · price(widthBlocks w)`. -/
def widthPrice : ℚ := ∑ w : Fin 3, widthWeight w * priceQ (widthBlocks w)

/-- Shared stratum masses `m_0, m_1, m_2` (`Uniform2752PhysSheet.mStrat`). -/
def sharedMass : Fin 3 → ℚ
  | ⟨0, _⟩ => 36 / (2160 * 4992 * 512)
  | ⟨1, _⟩ => 6 / (2160 * 512)
  | ⟨2, _⟩ => 6 / 2160

/-- Stage offer limits (`FSOwnerRedesign2752` / `SignerPriceCheck2752.md`). -/
def stageLimit : Fin 4 → ℕ
  | ⟨0, _⟩ => 1150000
  | ⟨1, _⟩ => 1100000
  | ⟨2, _⟩ => 1090041
  | ⟨3, _⟩ => 1328199

def stageMod : Fin 4 → ℕ
  | ⟨0, _⟩ => 128
  | ⟨1, _⟩ => 124
  | ⟨2, _⟩ => 78
  | ⟨3, _⟩ => 90

def stageCap : Fin 4 → ℕ
  | ⟨0, _⟩ => 12250
  | ⟨1, _⟩ => 11800
  | ⟨2, _⟩ => 9270
  | ⟨3, _⟩ => 10988

def stageBadBits : Fin 4 → ℕ
  | ⟨0, _⟩ => 19
  | ⟨1, _⟩ => 23
  | ⟨2, _⟩ => 28
  | ⟨3, _⟩ => 34

def stageLoss : Fin 4 → ℚ
  | ⟨0, _⟩ => 39 / 2 ^ 36 + 1 / 2 ^ 79
  | ⟨1, _⟩ => 1 / 2 ^ 33 + 1 / 2 ^ 85
  | ⟨2, _⟩ => 1 / 2 ^ 38 + 1 / 2 ^ 86
  | ⟨3, _⟩ => 1 / 2 ^ 44 + 1 / 2 ^ 86

def ordinaryPrice : Fin 4 → ℚ
  | ⟨0, _⟩ => widthPrice
  | ⟨1, _⟩ => priceQ 616738
  | ⟨2, _⟩ => priceQ 970458
  | ⟨3, _⟩ => priceQ 617736

def hardPrice : Fin 4 → ℚ
  | ⟨0, _⟩ => widthPrice * priceQ 1250000
  | ⟨1, _⟩ => priceQ 1870411
  | ⟨2, _⟩ => priceQ 2210765
  | ⟨3, _⟩ => priceQ 2100739

/-- Screened per-offer hit probability `x_i = (⌊2^24 / 131⌋ · screened_i) / 2^144` from
`Uniform2752.CountScreen.data`. -/
def k131 : ℕ := 2 ^ 24 / 131

def stageHitNum (i : Fin 4) : ℕ := k131 * (CountScreen.data i.val).screened
def stageHitDen : ℕ := 2 ^ 144

def stageBucketQ (i : Fin 4) : ℚ :=
  let m := stageMod i
  let num := (m + 1) * (2 ^ 120) + m
  let den := m * (2 ^ 120)
  (2 * m : ℚ) * powerQ num den (stageCap i) / (2 ^ 257 : ℚ)

def stageVetoQ (i : Fin 4) : ℚ :=
  let d := CountScreen.data i.val
  ((ceilDiv ((d.nx - d.screened) * 10 ^ 7) d.nx : ℚ) / 10 ^ 7) ^ 14

def stageBadQ (i : Fin 4) : ℚ := 1 / (2 ^ stageBadBits i : ℚ)

def stageBaseQ (i : Fin 4) : ℚ := stageLoss i + stageBucketQ i + stageVetoQ i

def stageFailQ (i : Fin 4) : ℚ :=
  stageBaseQ i +
    powerQ (stageHitDen - stageHitNum i) stageHitDen (stageLimit i) +
    if i.val < 2 then stageBadQ i / 8192 else 0

/-- All-stage surcharge success factor `A_i` (`SignerPriceCheck2752.md`). -/
def stageA (i : Fin 4) : ℚ :=
  ordinaryPrice i * ((CountScreen.data i.val).multiplier : ℚ) / 10 ^ 10 +
    hardPrice i * stageBadQ i

/-- All-stage surcharge failure factor `f_i` (`SignerPriceCheck2752.md`). -/
def stageF (i : Fin 4) : ℚ :=
  hardPrice i * (if i.val < 2 then stageFailQ i else stageBadQ i + stageVetoQ i)

def valAt (quotes : Fin 15 → ℕ) (j : Level) : ℚ := (quotes j : ℚ) / 10 ^ 6

def nextValAt (quotes : Fin 15 → ℕ) (j : Level) : ℚ :=
  if h : j.val + 1 < 15 then (quotes ⟨j.val + 1, h⟩ : ℚ) / 10 ^ 6 else 1

def skipCoeffQ (j : ℕ) : ℚ :=
  rate15 * (1 - accept2752 + accept2752 * ((j : ℚ) / 360))

def skipAt (quotes : Fin 15 → ℕ) (j : Level) : ℚ :=
  skipCoeffQ j.val * valAt quotes j

def y0At (terminalBlocks : ℕ) (v : ℚ) : ℚ :=
  stageA 0 * priceQ terminalBlocks + stageF 0 * v

def y1At (terminalBlocks : ℕ) (v : ℚ) : ℚ :=
  stageA 1 * y0At terminalBlocks v + stageF 1 * v

def y2At (terminalBlocks : ℕ) (v : ℚ) : ℚ :=
  stageA 2 * y1At terminalBlocks v + stageF 2 * v

def repeatsAt (terminalBlocks : ℕ) (v : ℚ) : ℚ :=
  sharedMass 0 * y0At terminalBlocks v * hardPrice 1 * hardPrice 2 * hardPrice 3 +
    sharedMass 1 * y1At terminalBlocks v * hardPrice 2 * hardPrice 3 +
    sharedMass 2 * y2At terminalBlocks v * hardPrice 3

def paidScale (extraBlocks : ℕ) : ℚ :=
  rate15 * accept2752 * priceQ extraBlocks

def sharedAt (terminalBlocks extraBlocks : ℕ) (quotes : Fin 15 → ℕ) (j : Level) : ℚ :=
  paidScale extraBlocks * ((6 * j.val : ℚ) / 5) * repeatsAt terminalBlocks (nextValAt quotes j)

def ownerAt (terminalBlocks extraBlocks : ℕ) (quotes : Fin 15 → ℕ) (j : Level) : ℚ :=
  paidScale extraBlocks * y0At terminalBlocks (nextValAt quotes j)

def gainQ : Fin 3 → ℚ
  | ⟨0, _⟩ => stageA 1
  | ⟨1, _⟩ => stageA 2
  | ⟨2, _⟩ => stageA 3

def lossAt (extraBlocks : ℕ) (quotes : Fin 15 → ℕ) (r : Fin 3) (j : Level) : ℚ :=
  match r with
  | ⟨0, _⟩ => paidScale extraBlocks * stageF 1 * nextValAt quotes j
  | ⟨1, _⟩ => paidScale extraBlocks * stageF 2 * nextValAt quotes j
  | ⟨2, _⟩ => paidScale extraBlocks * stageF 3 * nextValAt quotes j

theorem gainQ_nonneg (k : Fin 3) : 0 ≤ gainQ k := by
  have h : ∀ r : Fin 3, 0 ≤ gainQ r := by decide +kernel
  exact h k

/-- Factored `Bool` verifier evaluating `stageA`, `stageF`, `hardPrice`, and `priceQ` once
across all 15 levels (`decide +kernel`). -/
def checkLevels (terminalBlocks extraBlocks : ℕ) (quotes : Fin 15 → ℕ) : Bool :=
  let pTerm := priceQ terminalBlocks
  let pScale := paidScale extraBlocks
  let a0 := stageA 0
  let a1 := stageA 1
  let a2 := stageA 2
  let a3 := stageA 3
  let f0 := stageF 0
  let f1 := stageF 1
  let f2 := stageF 2
  let f3 := stageF 3
  let h1 := hardPrice 1
  let h2 := hardPrice 2
  let h3 := hardPrice 3
  (List.finRange 15).all fun j =>
    let vj := valAt quotes j
    let vnext := nextValAt quotes j
    let y0 := a0 * pTerm + f0 * vnext
    let o0 := pScale * y0
    let l0 := pScale * f1 * vnext
    let l1 := pScale * f2 * vnext
    let l2 := pScale * f3 * vnext
    let y1 := a1 * y0 + f1 * vnext
    let y2 := a2 * y1 + f2 * vnext
    let rep := sharedMass 0 * y0 * h1 * h2 * h3 + sharedMass 1 * y1 * h2 * h3 + sharedMass 2 * y2 * h3
    let sk := skipCoeffQ j.val * vj
    let sh := pScale * ((6 * j.val : ℚ) / 5) * rep
    decide (sk + sh + (a3 * (a2 * (a1 * o0 + l0) + l1) + l2) ≤ vj)

theorem checkLevels_sound {terminalBlocks extraBlocks : ℕ} {quotes : Fin 15 → ℕ}
    (h : checkLevels terminalBlocks extraBlocks quotes = true) (j : Level) :
    skipAt quotes j + sharedAt terminalBlocks extraBlocks quotes j +
      (gainQ 2 * (gainQ 1 * (gainQ 0 * ownerAt terminalBlocks extraBlocks quotes j +
        lossAt extraBlocks quotes 0 j) + lossAt extraBlocks quotes 1 j) +
        lossAt extraBlocks quotes 2 j) ≤ valAt quotes j := by
  have hall := List.all_eq_true.mp h j (List.mem_finRange j)
  exact of_decide_eq_true hall

theorem quotes15_levels_ok : checkLevels 154 0 quotes15 = true := by
  decide +kernel

/-- Lift any validated rational 15-level quote table with `quotes 0 ≤ 20324000000` directly into
the real-valued `Sheet` interface (`SignLogCapMomentFlow2752.Sheet`). -/
def mkRealSheet (terminalBlocks extraBlocks : ℕ) (quotes : Fin 15 → ℕ)
    (hlev : checkLevels terminalBlocks extraBlocks quotes = true)
    (hstart : quotes 0 ≤ 20324 * 10 ^ 6) : Sheet where
  value j := (valAt quotes j : ℝ)
  skip j := (skipAt quotes j : ℝ)
  shared j := (sharedAt terminalBlocks extraBlocks quotes j : ℝ)
  owner j := (ownerAt terminalBlocks extraBlocks quotes j : ℝ)
  gain k := (gainQ k : ℝ)
  loss r j := (lossAt extraBlocks quotes r j : ℝ)
  nonneg k := by exact_mod_cast gainQ_nonneg k
  start := by
    have hq : valAt quotes 0 ≤ 20324 := by
      unfold valAt
      rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 10 ^ 6)]
      exact_mod_cast hstart
    exact_mod_cast hq
  step j := by
    have hq := checkLevels_sound hlev j
    exact_mod_cast hq

/-- **Primary 15-level real-valued signing `Sheet` (`StepCensus 7.8.4` & `7.8.4.5`):**
`V₀ = 20323.937922 ≤ 20324`, `154`-block terminal output, all-stage success surcharge. -/
def sheet15 : Sheet :=
  mkRealSheet 154 0 quotes15 quotes15_levels_ok (by decide +kernel)

theorem sheet15_moment_rat :
    priceQ 395261 * valAt quotes15 0 ≤ (65517501596 : ℚ) / 10 ^ 6 := by
  decide +kernel

/-- Real-valued terminal signing moment (`StepCensus 7.8.4.5`):
`blockRate BUDGET_SIGN ^ 395261 * sheet15.value 0 ≤ 65517.501596 < 2^16 = 65536`. -/
theorem sheet15_terminal_moment_real :
    blockRate BUDGET_SIGN ^ 395261 * sheet15.value 0 ≤ (65517501596 : ℝ) / 10 ^ 6 ∧
      ((65517501596 : ℝ) / 10 ^ 6) < (2 : ℝ) ^ 16 := by
  constructor
  · have hpow : blockRate BUDGET_SIGN ^ 395261 ≤ (priceQ 395261 : ℝ) :=
      blockRate_pow_le_priceQ (by norm_num)
    have hv0 : (0 : ℝ) ≤ sheet15.value 0 := by
      change (0 : ℝ) ≤ (valAt quotes15 0 : ℝ)
      unfold valAt quotes15
      positivity
    have h1 : blockRate BUDGET_SIGN ^ 395261 * sheet15.value 0 ≤
        (priceQ 395261 : ℝ) * (valAt quotes15 0 : ℝ) :=
      mul_le_mul_of_nonneg_right hpow hv0
    have h2 : (priceQ 395261 : ℝ) * (valAt quotes15 0 : ℝ) ≤ (65517501596 : ℝ) / 10 ^ 6 := by
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr sheet15_moment_rat
    exact h1.trans h2
  · norm_num

#print axioms gainQ_nonneg
#print axioms checkLevels_sound
#print axioms quotes15_levels_ok
#print axioms sheet15_moment_rat
#print axioms sheet15_terminal_moment_real
#print axioms sheet15
end
end Alias29.U2752.LogCap.Price
