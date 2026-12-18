import Uniform2754ChainGuardScalar
import Uniform2754ChainBinsBlend
namespace Uniform2754.ChainGuard
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Saturate
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

def laneNum (q : ℕ) := 39*135*255^15*16773*4002*745*q*25
def laneDen (k i : ℕ) := 2^80*29*_root_.Alias29.Integer.zm*78*k*2^i

theorem denPos {k : ℕ} (hk : k ≠ 0) (i : ℕ) : 0 < laneDen k i := by
  have hz : 0 < _root_.Alias29.Integer.zm := by decide
  unfold laneDen;positivity

theorem factor (q k i : ℕ) :
    ratio q k * Lanes.factor i * unitScale = (laneNum q:ℚ)/laneDen k i := by
  unfold ratio Lanes.factor unitScale laneNum laneDen
  have w : Short2755.Primary.RootGame.Moment.width = 78/100 := rfl
  rw [w]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def clip (m t : ℚ) := if 2*t ≤ m then t else m-m*m/(4*t)

def lane (q k l w h i : ℕ) : ℚ :=
  let m := value k l w h false
  if i=0 ∨ k=0 then m else
    clip m (value k l w h true*((laneNum q:ℚ)/laneDen k i))

variable {H : Type} [Fintype H] [DecidableEq H]

theorem laneEq (g : H → Paired.Status) (i : ℕ) :
    endCost (tightPrice g) (Fintype.card H) (ChainBins.count g) unitScale i / unitScale =
      lane (Fintype.card H) (ChainBins.count g) (cohort g .free).card
        (cohort g .older).card (cohort g .fresh).card i := by
  unfold endCost lane
  dsimp only
  split
  · rw [mul_div_cancel_right₀ _ scalePos.ne',exactPrice]
  rw [quoteClosed (ticketPositive g false) scalePos,exactPrice,exactPrice,clip,←factor]
  simp only [mul_assoc]

def terminalRow (s : H → Kind) (i : ℕ) :=
  lane (Fintype.card H) (population s .center) (population s .free)
    (population s .older) (population s .fresh) i

theorem memoLast {D : Support H} {F : ℕ → Table H}
    (upper : ∀ s, D 11 s → ∀ i, i ≤ 65 → terminalRow s i ≤ F 11 s i)
    (g : H → Paired.Status) (hd : D 11 (fun j => kind 11 (g j))) (i : ℕ) (hi : i ≤ 65) :
    endCost (tightPrice g) (Fintype.card H) (ChainBins.count g) unitScale i / unitScale ≤
      F 11 (fun j => kind 11 (g j)) i := by
  rw [laneEq]
  exact upper _ hd i hi

#print axioms memoLast
end
end Uniform2754.ChainGuard
