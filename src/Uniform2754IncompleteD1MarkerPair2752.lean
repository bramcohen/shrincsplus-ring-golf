import Uniform2754IncompleteD1ThreeNodes
import Uniform2754IncompleteD1AreaSchedule2752

/-! Bounds for the two inner D1 marker nodes from the outer coefficients.
See docs/reduction/D1MarkerPair2752.md. -/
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
namespace Stem.D1.At2752.MarkerPair

open _root_.Uniform2754.GridCalc (forestPrice)

theorem sixPrice (j : ℕ) :
    Forest.Between 2 1 ((trim : ℚ) * (forestPrice 8 6 j : ℚ))
      (forestPrice 8 4 j : ℚ) (forestPrice 8 8 j : ℚ) := by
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
  have step : (trim * forestPrice 8 6 j)^2 ≤ forestPrice 8 4 j * forestPrice 8 8 j := by
    apply le_of_pow_le_pow_left₀ (show (8:ℕ) ≠ 0 by decide) zero_le
    rw [←pow_mul,show 2*8 = 8*2 by decide,pow_mul,mul_pow (forestPrice 8 4 j)]
    refine (pow_le_pow_left₀ zero_le (trimRoot (n:=8) (by decide) (h.pow 6)) 2).trans ?_
    rw [←pow_mul,show 6*2 = 4+8 by decide,pow_add]
    exact mul_le_mul (Terminal.grid.sound 8 _ (by decide)) (Terminal.grid.sound 8 _ (by decide)) zero_le zero_le
  simpa only [NNRat.cast_mul,NNRat.cast_pow,show 2-1 = (1:ℕ) by decide,pow_one] using
    (NNRat.cast_le (K:=ℚ)).mpr step

theorem sixNode (g : ℤ) (b : ℕ) (gap : ℤ) (c r : ℕ) (need : Bool) :
    let z := rawNode g b gap c r need
    ((trim:ℚ)^r * z 6)^2 ≤ z 4 * z 8 := by
  have h := Forest.replayBetween (show 1 < 2 by decide) g b gap
    (x := fun i => (trim:ℚ) * (forestPrice 8 6 i.1 : ℚ))
    (y := fun i => (forestPrice 8 4 i.1 : ℚ))
    (z := fun i => (forestPrice 8 8 i.1 : ℚ))
    (fun i _ => sixPrice i.1) c (-1) 0 need r
  simpa only [rawNode,replayScale,show 2-1 = (1:ℕ) by decide,pow_one] using h.bound

structure Bounds (g : ℤ) (b : ℕ) (gap : ℤ) (c r : ℕ) (need : Bool)
    (z : ℕ → ℚ≥0) : Prop where
  four : rawNode g b gap c r need 4 ≤ z 4
  eight : rawNode g b gap c r need 8 ≤ z 8
  six : (z 4 : ℚ) * z 8 ≤ ((trim : ℚ)^r * z 6)^2
  seven : (z 6 : ℚ) * z 8 ≤ ((trim : ℚ)^r * z 7)^2

theorem Bounds.three {g : ℤ} {b : ℕ} {gap : ℤ} {c r : ℕ} {need : Bool}
    {z : ℕ → ℚ≥0} (h : Bounds g b gap c r need z) : ThreeNodes g b gap c r need z := by
  refine ⟨h.four, ?_, h.eight, h.seven⟩
  have pos : 0 < (trim : ℚ) := by norm_num [trim]
  have nn : 0 ≤ rawNode g b gap c r need 8 :=
    (bigReplay g b gap (fun i => (forestPrice 8 8 i.1 : ℚ))
      (fun i => bigPrice i.1 8) c (-1) 0 need r).nn
  apply le_of_mul_le_mul_left _ (pow_pos pos r)
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  exact (sixNode g b gap c r need).trans
    ((mul_le_mul h.four h.eight nn (NNRat.coe_nonneg _)).trans h.six)

theorem grouped {q t L c r b : ℕ} {z : ℕ → ℚ≥0}
    (h : Bounds L b (markerGap q t L b) c r false z)
    (pos : 0 < c) (hb : b ≤ Secondary.height t L) :
    trim * ∑ j ∈ range b, chord Terminal.grid r (markerValues q t L c (j+1) r) ≤
      chord Terminal.grid r z :=
  (groupedNodes q t L c b r pos hb).trans h.three.chordBound

def routes (code : ℕ → ℕ → ℕ) : Routes where
  forest L c _ := code L c
  area _ := 0

def fee (q t b r : ℕ) :=
  rate firstWindows Terminal.grid Terminal.repairPrice q t r (routeOf t b).val

structure Quote (q t L c b : ℕ) (v : ℚ≥0) where
  nodes : ℕ → ℕ → ℚ≥0
  rates : ℕ → ℚ≥0
  marks : ℕ → ℚ≥0
  cover : ∀ r ≤ q, Bounds L (Secondary.height t L)
    (markerGap q t L (Secondary.height t L)) c r false (nodes r)
  rate_le : ∀ r ≤ q, fee q t b r ≤ rates r
  mark_le : ∀ r ≤ q, chord Terminal.grid r (nodes r) ≤ marks r
  total : ∑ r ∈ range (q+1), rates r * marks r ≤ trim * v

variable {q t m L c : ℕ} {code : ℕ → ℕ → ℕ} {v : ℚ≥0}

theorem Quote.sound (h : Quote q t L c (code L c) v) (pos : 0 < c) :
    markerOf (schedule (routes code)) q t L c ≤ v := by
  apply le_of_mul_le_mul_left _ (by norm_num [trim] : 0 < trim)
  refine le_trans ?_ h.total
  rw [markerOf, List.map_ofFn, List.sum_ofFn]
  let F (j : ℕ) := ∑ r ∈ range (q+1), fee q t (code L c) r *
    chord Terminal.grid r (markerValues q t L c (j+1) r)
  change trim * ∑ i : Fin (Secondary.height t L), F i.val ≤ _
  rw [Fin.sum_univ_eq_sum_range F]
  unfold F
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro r hr
  have le := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [←mul_sum, mul_left_comm]
  exact mul_le_mul (h.rate_le r le)
    ((grouped (q:=q) (t:=t) (h.cover r le) pos le_rfl).trans (h.mark_le r le))
    zero_le zero_le

def words (q t : ℕ) (code : ℕ → ℕ → ℕ) (amount : ℕ → ℕ → ℚ≥0) (L c : ℕ) :=
  if L ≤ gapLimit q (t+11) then amount L c else
    markerOf (schedule (routes code)) q t L c

theorem markerWords {amount : ℕ → ℕ → ℚ≥0}
    (h : ∀ L c, Live (schedule (routes code)) q m L c → L ≤ gapLimit q (t+11) →
      Quote q t L c (code L c) (amount L c)) :
    MarkerWords (schedule (routes code)) (words q t code amount) q t m := by
  intro L c live
  unfold words
  split
  · rename_i within
    exact (h L c live within).sound (by have := live.2.2.1; omega)
  exact le_rfl

#print axioms Quote.sound
#print axioms markerWords
#print axioms sixPrice
#print axioms sixNode
#print axioms Bounds.three
#print axioms grouped
end Stem.D1.At2752.MarkerPair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
