import Uniform2752FinalPAveraged

/-! Statement and proofs.

New module: the last step (§6.3) of docs/reduction/Uniform2754WorkerThreeStatus.md, which turns the
class bounds of §§5–6 into the input `Strong2754P.Comparison`.

At every usable key `k` the note supplies a nonempty class `Sₖ` and four finite rational means:
`kept k` (the mean of the kept reward on `Sₖ`), `D k` (the mean due), `R k` (the residual: clear,
moved, kept wins) and `O k` (the overlap). Named hypotheses, all taken as given here:
* `hkept` (Status (2), with (1) the law `keys` of the comparison): `amount k = [kept k]₊`;
* `hbill` (Status (13), the class form of `Trial.exact_billing` with `keptRecord_actualSide`):
  `kept k ≤ D k + R k - O k`;
* `hO` (`O k ≥ 0`);
* `hmain`, `hrare` (Status (14) averaged over the common coin, the per-menu `Engine.reader_bound`):
  `D k ≤` the `Strong2754P.quote` mean at the main game for every permitted `L` and row on a strong
  key, and at the wide game with `L = 2^40` and any row on a usable key that is not strong;
* `hother` (Status (5)): `amount k ≤ 1` on unusable keys.
`comparison_of_classes` then gives `Comparison P fail coin v adv 0 Q amount gap` with
`gap k = [R k]₊` on usable keys and `0` elsewhere (`n = 0`, so `rareCost` is the quote mean:
`rareCost_zero`). `strong_usable` is the threshold comparison. The hypotheses are jointly
satisfiable (for example `amount = 0`, `kept = D = R = O = 0`). -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Final2754
variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (P : _root_.Alias29.U2754.DigestP.Point)
    (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Wide.Scan2754P.Input P) (adv : K → C → Adv Salt Msg Answer)
    (Q : ℕ) (amount : K → ℝ≥0∞)

theorem strong_usable {x : Failures} (h : strong x) : usable x := by
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨a, by omega, by omega, by omega⟩

/-- With no scan tries (`n = 0`) the rare cost is the quote mean alone. -/
theorem rareCost_zero (k : K) (h : usable (fail k)) (w : Row) :
    rareCost P fail coin v adv (fun _ _ => 0) Q k h w =
      (coin k).ev fun i =>
        Strong2754P.quote (Q-2) (Wide.Scan2754P.game P (Wide.data h) (v k i)) (adv k i) (2^40) w := by
  unfold rareCost
  simp

/-- The residual cast to a gap, zero off usable keys. -/
def residualGap (R : K → ℚ) (k : K) : ℝ≥0∞ :=
  if usable (fail k) then ENNReal.ofReal (R k : ℝ) else 0

private theorem step {a d r o c : ℚ} (hb : a ≤ d + r - o) (ho : 0 ≤ o) (hc : d ≤ c) :
    ENNReal.ofReal (a : ℝ) ≤ ENNReal.ofReal (c : ℝ) + ENNReal.ofReal (r : ℝ) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  exact_mod_cast (show a ≤ c + r by linarith)

/-- Status §6.3: the class bounds give every field of `Comparison`. -/
theorem comparison_of_classes (kept D R O : K → ℚ)
    (hkept : ∀ k, usable (fail k) → amount k = ENNReal.ofReal (kept k : ℝ))
    (hbill : ∀ k, usable (fail k) → kept k ≤ D k + R k - O k)
    (hO : ∀ k, 0 ≤ O k)
    (hmain : ∀ L, Stopped.permitted (Q-2) L → ∀ w k (h : strong (fail k)),
      D k ≤ mainCost P fail coin v adv Q k h L w)
    (hrare : ∀ w k, ¬ strong (fail k) → ∀ h : usable (fail k),
      D k ≤ (coin k).ev fun i =>
        Strong2754P.quote (Q-2) (Wide.Scan2754P.game P (Wide.data h) (v k i)) (adv k i) (2^40) w)
    (hother : ∀ k, ¬ usable (fail k) → amount k ≤ 1) :
    Comparison P fail coin v adv (fun _ _ => 0) Q amount (residualGap fail R) where
  main L hL w k h := by
    have hu := strong_usable h
    rw [hkept k hu, residualGap, if_pos hu]
    exact step (hbill k hu) (hO k) (hmain L hL w k h)
  rare w k hs h := by
    rw [hkept k h, residualGap, if_pos h, rareCost_zero]
    exact step (hbill k h) (hO k) (hrare w k hs h)
  other k h := hother k h

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
