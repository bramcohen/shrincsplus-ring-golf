import Uniform2754ChainGuardScalar
import Uniform2754ChainBinsBlend
namespace Uniform2754.ChainGuard
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Saturate
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
section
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

def roundUp (a b : ℕ) := ceilDiv (a * U) b
theorem roundOK (a b : ℕ) (hb : 0 < b) :
    (a:ℚ)/b ≤ (roundUp a b:ℚ)/U := by
  rw [div_le_div_iff₀ (by positivity) (by unfold U;positivity)]
  exact_mod_cast ceilOK (a*U) b hb

def roundClip (x y z : ℕ) :=
  if 2*y ≤ x then roundUp y z else roundUp (x*(4*y-x)) (z*(4*y))

theorem clipOK (x y z : ℕ) (hz : 0 < z) :
    clip ((x:ℚ)/z) ((y:ℚ)/z) ≤ (roundClip x y z:ℚ)/U := by
  have eq : 2*((y:ℚ)/z) ≤ x/z ↔ 2*y ≤ x := by
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
    exact_mod_cast Iff.rfl
  simp only [clip,eq,roundClip]
  split
  · exact roundOK _ _ hz
  rename_i h
  have hy : 0 < y := by omega
  refine le_trans (le_of_eq ?_) (roundOK _ _ (by positivity))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show x ≤ 4*y by omega)]
  push_cast
  field_simp

def dyadic (q k l w h i : ℕ) :=
  let A := numerator k l w h false
  let B := numerator k l w h true
  let D := denom*2048^(l+(w+h))
  if i=0 ∨ k=0 then roundUp A D else
    roundClip (A*laneDen k i) (B*laneNum q) (D*laneDen k i)

theorem dyadicOK (q k l w h i : ℕ) :
    lane q k l w h i ≤ (dyadic q k l w h i:ℚ)/U := by
  have hd : 0 < denom := by decide
  have d : 0 < denom*2048^(l+(w+h)) := by positivity
  unfold lane dyadic
  dsimp only
  split
  · simpa [value] using roundOK (numerator k l w h false) _ d
  rename_i h0
  have n := denPos (not_or.mp h0).2 i
  refine le_trans (le_of_eq ?_) (clipOK _ _ _ (Nat.mul_pos d n))
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,value]
  rw [mul_div_mul_right _ _ (show (laneDen k i:ℚ) ≠ 0 by positivity),div_mul_div_comm]

variable {H : Type} [Fintype H] [DecidableEq H]

def roundedRow (s : H → Kind) (i : ℕ) := dyadic (Fintype.card H) (population s .center)
  (population s .free) (population s .older) (population s .fresh) i

theorem memoDyadic {D : Support H} {F : ℕ → Table H}
    (upper : ∀ s, D 11 s → ∀ i, i ≤ 65 → (roundedRow s i:ℚ)/U ≤ F 11 s i)
    (g : H → Paired.Status) (hd : D 11 (fun j => kind 11 (g j))) (i : ℕ) (hi : i ≤ 65) :
    endCost (tightPrice g) (Fintype.card H) (ChainBins.count g) unitScale i / unitScale ≤
      F 11 (fun j => kind 11 (g j)) i :=
  memoLast (fun s hs j hj => (dyadicOK ..).trans (upper s hs j hj)) g hd i hi

#print axioms memoDyadic
end
end Uniform2754.ChainGuard
