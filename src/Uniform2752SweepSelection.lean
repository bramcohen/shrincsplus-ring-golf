import Uniform2752LargeSweepActive
import Uniform2752LargeSweepCompare
import Uniform2752LargeFirstTipPrice
import Uniform2752SweepDirected

/-!
# Computable selection and late-forest checker for Heavy `3.1.2` (`sweepRetained`)

Bridges `Donor.cumulant` / `Donor.mixed` (`Uniform2752LargeSweepCompare`) and
`Refresh.tip_rounded` (`Uniform2752LargeFirstTipPrice`) to pure-`Int` / pure-`ℕ`
decidable checkers for `active_acquire` (`t < 36`) and the late forest (`36 ≤ t < 44`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelection
open Finset Contacts LargePort.Donor LargePort.FirstCover.Refresh
open LargePort.SweepDirected
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Exact small-marker weight multiplicities: `(1, 2), (2, 129), (4, 65), (8, 33), (16, 17), (32, 9), (64, 5)`.
Total `2 + 129 + 65 + 33 + 17 + 9 + 5 = 260` small sites (omitting the 3 weight-128 singletons). -/
def smallWeightMults : List (ℕ × ℕ) :=
  [(1, 2), (2, 129), (4, 65), (8, 33), (16, 17), (32, 9), (64, 5)]

/-- Total power sum `∑_{w < 128} w^p` over all 259 small marker sites. -/
def totalSmallPow (p : ℕ) : ℕ :=
  (smallWeightMults.map fun (w, n) => n * w ^ p).sum

/-- Power sum over remaining small sites after removing multiset `J`. -/
def remPow (J : List ℕ) (p : ℕ) : ℤ :=
  (totalSmallPow p : ℤ) - ((J.map fun w => (w ^ p : ℤ)).sum)

/-- Integer raw moment `raw x b f g k` matching `Donor.raw`. -/
def rawInt (x b f g : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => x
  | 2 => x^2 + b
  | 3 => x^3 + 3*x*b + f
  | 4 => x^4 + 6*x^2*b + 3*b^2 + 4*x*f + g
  | _ => 0

theorem rawInt_eq (x b f g : ℤ) (k : ℕ) :
    (rawInt x b f g k : ℚ) = Donor.raw (x : ℚ) (b : ℚ) (f : ℚ) (g : ℚ) k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => simp [rawInt, Donor.raw]
  | k + 5 => simp [rawInt, Donor.raw]

/-- Integer cumulant `cumulantInt r J z k` matching `Donor.cumulant`. -/
def cumulantInt (r : ℕ) (J : List ℕ) (z : ℤ) (k : ℕ) : ℤ :=
  let rz : ℤ := r
  let p1 := remPow J 1
  let p2 := remPow J 2
  let p3 := remPow J 3
  let p4 := remPow J 4
  rawInt (z + rz * p1)
    (rz * (2048 - rz) * p2)
    (rz * (2048 - rz) * (2048 - 2 * rz) * p3)
    (rz * (2048 - rz) * (2048^2 - 6 * rz * (2048 - rz)) * p4) k

/-- Unscaled finite difference `mixedInt r F sites z = 2048^sites.length * Donor.mixed r F sites z`. -/
def mixedInt (r : ℕ) (F : ℤ → ℤ) : List ℕ → ℤ → ℤ
  | [], z => F z
  | w :: ws, z => (r : ℤ) * (mixedInt r F ws (z + 2048 * (w : ℤ)) - mixedInt r F ws z)

theorem mixedInt_eq (r : ℕ) (F : ℤ → ℤ) (Fq : ℚ → ℚ)
    (hF : ∀ z : ℤ, (F z : ℚ) = Fq (z : ℚ)) (sites : List ℕ) (z : ℤ) :
    (mixedInt r F sites z : ℚ) =
      (2048 : ℚ) ^ sites.length * Donor.mixed (r : ℚ) Fq (sites.map fun w => (w : ℚ)) (z : ℚ) := by
  induction sites generalizing z with
  | nil => simp [mixedInt, Donor.mixed, hF]
  | cons w ws ih =>
    simp only [mixedInt, List.map_cons, List.length_cons, Donor.mixed, Int.cast_mul, Int.cast_sub]
    rw [ih (z + 2048 * (w : ℤ)), ih z]
    push_cast
    ring

/-- Cleared integer value of `V_J = 2048^J.length * chosen(r, J, d)` (matching `Uniform2754WorkerThreeEarlyRates.chosen`). -/
def chosenInt (r : ℕ) (J : List ℕ) (d : ℕ) : ℤ :=
  mixedInt r (fun z => cumulantInt r J z d) J.reverse 0

/-- All 7 small weights in order. -/
def smallWeights : List ℕ := [1, 2, 4, 8, 16, 32, 64]

/-- Check `ratios` witness `(one, R_num, R_den)` for `(r, d)`:
for every non-empty small multiset `J` of size `1 ≤ |J| ≤ d`,
`chosenInt r J d * R_den(|J|-1) ≤ R_num(|J|-1) * ∏_{w ∈ J} one(w)`. -/
def checkOneRatio (r d : ℕ) (one : List ℕ) (rNum rDen : List ℕ) (J : List ℕ) : Bool :=
  let k := J.length
  let v := chosenInt r J d
  let prodOne := (J.map fun w =>
    match w with
    | 1 => one.getD 0 0 | 2 => one.getD 1 0 | 4 => one.getD 2 0
    | 8 => one.getD 3 0 | 16 => one.getD 4 0 | 32 => one.getD 5 0
    | _ => one.getD 6 0).prod
  let rn := rNum.getD (k - 1) 0
  let rd := rDen.getD (k - 1) 1
  decide (0 < rd) && decide (0 ≤ v) &&
    decide (v * (rd : ℤ) ≤ (rn : ℤ) * (prodOne : ℤ) * (2048 : ℤ) ^ k)

/-- All nonempty multisubsets of `smallWeights` of size `1 ≤ |J| ≤ d`, respecting multiplicities. -/
def smallMultisets : ℕ → List (List ℕ)
  | 0 => []
  | 1 => smallWeights.map fun w => [w]
  | d + 1 =>
    let prev := smallMultisets d
    let ext := prev.flatMap fun J =>
      let last := J.getLastD 1
      (smallWeights.filter fun w => last ≤ w).filterMap fun w =>
        let cnt := (J.filter (· == w)).length
        let lim := match w with
          | 1 => 2 | 2 => 129 | 4 => 65 | 8 => 33 | 16 => 17 | 32 => 9 | _ => 5
        if cnt < lim then some (J ++ [w]) else none
    prev ++ ext

/-- Certify one `(r, d)` ratio entry `(M, one, rNum, rDen)`:
1. `M = chosenInt r [] d`,
2. `2048 * one[i] = chosenInt r [smallWeights[i]] d` for all `i < 7`,
3. `checkOneRatio r d one rNum rDen J` for every `J ∈ smallMultisets d`. -/
def checkRatioEntry (r d M : ℕ) (one rNum rDen : List ℕ) : Bool :=
  let okM := decide (chosenInt r [] d = (M : ℤ))
  let okOne := (List.range 7).all fun i =>
    decide (chosenInt r [smallWeights.getD i 1] d = 2048 * (one.getD i 0 : ℤ))
  let okAll := (smallMultisets d).all fun J =>
    checkOneRatio r d one rNum rDen J
  okM && okOne && okAll

/-- Check `active_acquire`'s 4 scalar inequalities for one root `(r, d, c, A, h, rho88)`:
- `A` has 8 entries (`A_0..A_6` small weights, `A_7` weight-128 singleton) in units of `2^-23`,
- `rho88` is the root's income cap in units of `2^-88`. -/
def checkRootSelection (r d c h rho88 : ℕ) (A : List ℕ)
    (M : ℕ) (one : List ℕ) (rNum rDen : List ℕ) : Bool :=
  if c = 0 then
    -- Dropped root: constant 1 with zero outgoing sites
    decide (2^88 ≤ rho88)
  else
    let Y := r * 2048 ^ (d - 1) * c ^ d
    let N := M + 5 * Y
    let denom := (2048 * c) ^ d
    if denom ≤ N then
      -- Constant-1 alternative: zero outgoing sites, H = 1
      decide (2^88 ≤ rho88)
    else
      let okM := decide (0 < M)
      let okSingle := decide (Y * 2^23 ≤ N * A.getD 7 0)
      let okRounded := (List.range 7).all fun i =>
        decide (h * one.getD i 0 ≤ M * A.getD i 0)
      let okScale := (List.range d).all fun idx =>
        let k := idx + 1
        decide (rNum.getD idx 0 * (2^23 * M) ^ k ≤ rDen.getD idx 1 * N * h ^ k)
      let okIncome := decide (N * 2^88 ≤ rho88 * denom)
      okM && okSingle && okRounded && okScale && okIncome

/-- Check the late-forest inequality for `t ∈ 36..43`:
`(P[t] + P[t+1]) / 2048 + complete (2^88) 2048 (44 - t) r ≤ rho88 / 2^88`. -/
def checkLateRoot (t Pt Pt1 r rho88 : ℕ) : Bool :=
  let tail :=
    if t = 43 then (r * 2^88 + 2047) / 2048
    else Uniform2752InteriorBandRates.complete (2^88) 2048 (44 - t) r
  decide (0 < r) && decide (r ≤ 2048) &&
    decide ((Pt + Pt1) * 2^88 + tail * 2048 ≤ rho88 * 2048)

theorem checkLateRoot_sound (t Pt Pt1 r rho88 : ℕ)
    (hok : checkLateRoot t Pt Pt1 r rho88 = true) :
    0 < r ∧ r ≤ 2048 ∧
    ((Pt : ℚ) + (Pt1 : ℚ)) / 2048 +
      (if t = 43 then (r : ℚ) / 2048
       else (Uniform2752InteriorBandRates.complete (2^88) 2048 (44 - t) r : ℚ) / 2^88) ≤
      (rho88 : ℚ) / 2^88 := by
  unfold checkLateRoot at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hr0, hrle⟩, hle⟩ := hok
  refine ⟨hr0, hrle, ?_⟩
  split_ifs with ht43
  · have hceil : (r : ℚ) / 2048 ≤ (((r * 2^88 + 2047) / 2048 : ℕ) : ℚ) / 2^88 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnat : r * 2^88 ≤ ((r * 2^88 + 2047) / 2048) * 2048 := by
        have hr := Nat.mod_lt (r * 2^88 + 2047) (by decide : 0 < 2048)
        have hd := Nat.div_add_mod (r * 2^88 + 2047) 2048
        rw [mul_comm] at hd; omega
      exact_mod_cast hnat
    have hq : ((Pt : ℚ) + (Pt1 : ℚ)) / 2048 + (((r * 2^88 + 2047) / 2048 : ℕ) : ℚ) / 2^88 ≤
        (rho88 : ℚ) / 2^88 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have hle' : ((Pt + Pt1) * 2^88 + ((r * 2^88 + 2047) / 2048) * 2048 : ℚ) ≤ (rho88 * 2048 : ℚ) := by
        exact_mod_cast (by simpa [ht43] using hle)
      linarith
    linarith
  · rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have hle' : ((Pt + Pt1) * 2^88 + Uniform2752InteriorBandRates.complete (2^88) 2048 (44 - t) r * 2048 : ℚ) ≤
        (rho88 * 2048 : ℚ) := by
      exact_mod_cast (by simpa [ht43] using hle)
    linarith

#print axioms rawInt_eq
#print axioms mixedInt_eq
#print axioms checkLateRoot_sound
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelection
