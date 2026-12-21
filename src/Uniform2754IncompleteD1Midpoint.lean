import Uniform2754IncompleteD1LargeReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open _root_.Uniform2754.GridCalc (forestPrice)

theorem midPrice (j : ℕ) :
    Forest.Between 2 1 ((trim : ℚ) * (forestPrice 8 7 j : ℚ))
      (forestPrice 8 6 j : ℚ) (forestPrice 8 8 j : ℚ) := by
  have h : Large (labelBase j) := by
    cases j with
    | zero => exact Or.inl (by apply NNRat.coe_injective; change (2:ℚ)^0-1 = 0; norm_num)
    | succ j =>
      right
      apply (NNRat.cast_le (K:=ℚ)).mp
      rw [NNRat.cast_one]
      change 1 ≤ (2:ℚ)^(j+1)-1
      rw [pow_succ]
      linarith [one_le_pow₀ (n := j) (by norm_num : (1:ℚ) ≤ 2)]

  refine ⟨by positivity,by positivity,by positivity,?_⟩
  have step : (trim * forestPrice 8 7 j)^2 ≤ forestPrice 8 6 j * forestPrice 8 8 j := by
    apply le_of_pow_le_pow_left₀ (show (8:ℕ) ≠ 0 by decide) zero_le
    rw [←pow_mul,show 2*8 = 8*2 by decide,pow_mul,mul_pow (forestPrice 8 6 j)]
    refine (pow_le_pow_left₀ zero_le (trimRoot (n:=8) (by decide) (h.pow 7)) 2).trans ?_
    rw [←pow_mul,show 7*2 = 6+8 by decide,pow_add]
    exact mul_le_mul (Terminal.grid.sound 8 _ (by decide)) (Terminal.grid.sound 8 _ (by decide)) zero_le zero_le
  simpa only [NNRat.cast_mul,NNRat.cast_pow,show 2-1 = (1:ℕ) by decide,pow_one] using
    (NNRat.cast_le (K:=ℚ)).mpr step

theorem replayScale (g : ℤ) (b : ℕ) (gap : ℤ) (w : Spot → ℚ) (a : ℚ)
    (c : ℕ) (l y : ℤ) (need : Bool) (r : ℕ) :
    Forest.replay g b gap (fun i => a*w i) c l y need r =
      a^r * Forest.replay g b gap w c l y need r := by
  induction c generalizing l y need r with
  | zero =>
    simp only [Forest.replay]
    split
    · rename_i h
      rw [h.2.2,pow_zero,one_mul]
    rw [mul_zero]
  | succ c ih =>
    simp only [Forest.replay,mul_sum]
    apply sum_congr rfl
    intro i _
    cases r with
    | zero => exact ih _ _ _ 0
    | succ r =>
      simp only [Forest.liftMark,ih,pow_succ]
      ring

def rawNode (g : ℤ) (b : ℕ) (gap : ℤ) (c r : ℕ) (need : Bool) (e : ℕ) : ℚ :=
  Forest.replay g b gap (fun i => (forestPrice 8 e i.1 : ℚ)) c (-1) 0 need r

theorem midNode (g : ℤ) (b : ℕ) (gap : ℤ) (c r : ℕ) (need : Bool) :
    let z := rawNode g b gap c r need
    ((trim:ℚ)^r * z 7)^2 ≤ z 6 * z 8 := by
  have h := Forest.replayBetween (show 1 < 2 by decide) g b gap
    (x := fun i => (trim:ℚ) * (forestPrice 8 7 i.1 : ℚ))
    (y := fun i => (forestPrice 8 6 i.1 : ℚ))
    (z := fun i => (forestPrice 8 8 i.1 : ℚ))
    (fun i _ => midPrice i.1) c (-1) 0 need r
  simpa only [rawNode,replayScale,show 2-1 = (1:ℕ) by decide,pow_one] using h.bound

#print axioms midNode
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
