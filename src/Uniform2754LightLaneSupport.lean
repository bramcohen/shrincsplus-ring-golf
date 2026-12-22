import Uniform2754ChainRadiusProofJointShiftLightSixLanes

/-! UNTESTED. Every nonzero radix-29 coefficient has a pair of counts
whose sum fits in the span. No assumption on the tag choices is needed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Polynomial
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open _root_.Uniform2754.Small.Packed
noncomputable section
set_option maxHeartbeats 2200000

private def LaneSupport (n : ℕ) (P : ℕ[X]) : Prop :=
  ∀ a, P.coeff a ≠ 0 → ∃ i j : ℕ, i+j ≤ n ∧ a = 29*j+i

private theorem lane_one : LaneSupport 0 1 := by
  intro a ha
  have h : a = 0 := by
    by_contra hn
    simp [coeff_one, hn, Ne.symm hn] at ha
  exact ⟨0, 0, le_rfl, h⟩

private theorem lane_mul {n m : ℕ} {P Q : ℕ[X]}
    (hp : LaneSupport n P) (hq : LaneSupport m Q) : LaneSupport (n+m) (P*Q) := by
  intro a ha
  rw [coeff_mul] at ha
  obtain ⟨⟨b,c⟩, hbc, h⟩ := exists_ne_zero_of_sum_ne_zero ha
  have he : b+c = a := HasAntidiagonal.mem_antidiagonal.mp hbc
  have nz : P.coeff b ≠ 0 ∧ Q.coeff c ≠ 0 := mul_ne_zero_iff.mp h
  obtain ⟨i,j,hij,hb⟩ := hp b nz.1
  obtain ⟨t,k,htk,hc⟩ := hq c nz.2
  exact ⟨i+t, j+k, by omega, by omega⟩

private theorem lane_factor (e u n : ℕ) :
    LaneSupport n ((Polynomial.C e * Polynomial.X^1 + (Polynomial.C u * Polynomial.X^29 + 1))^n) := by
  have one : LaneSupport 1 (Polynomial.C e * Polynomial.X^1 + (Polynomial.C u * Polynomial.X^29 + 1)) := by
    intro a ha
    by_cases h0 : a = 0
    · exact ⟨0, 0, by decide, h0⟩
    by_cases h1 : a = 1
    · exact ⟨1, 0, by decide, h1⟩
    by_cases h29 : a = 29
    · exact ⟨0, 1, by decide, h29⟩
    exfalso
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_one,
      if_neg h0, if_neg h1, if_neg h29, if_neg (Ne.symm h0),
      if_neg (Ne.symm h1), if_neg (Ne.symm h29), add_zero] at ha
    exact ha rfl
  induction n with
  | zero => rw [pow_zero]; exact lane_one
  | succ n ih => rw [pow_succ]; exact lane_mul ih one

private theorem lane_series (b : ℕ) (cs : List PhysicalSum.ChainRim.Duty.LatePair.Joint.Group)
    (age : ∀ c ∈ cs, b+c.age = 29) :
    LaneSupport (span cs) (jointSeries b (cs.map (setLane 1))) := by
  induction cs with
  | nil => exact lane_one
  | cons c cs ih =>
    have hc := age c (by simp)
    have ht := ih (fun z hz => age z (List.mem_cons_of_mem _ hz))
    simp only [span, List.map_cons, List.sum_cons, jointSeries, setLane, hc]
    exact lane_mul (lane_factor c.enter c.unit c.n) ht

theorem laneWord_zero (cs : List PhysicalSum.ChainRim.Duty.LatePair.Joint.Group)
    (age x y : ℕ) (sz : span cs ≤ 28) (small : x ≤ 28)
    (ok : ∀ c ∈ cs, c.enter+c.unit ≤ 16) (same : ∀ c ∈ cs, 29-age+c.age = 29)
    (outside : span cs < x+y) : laneWord cs age x y = 0 := by
  have fit : (jointSeries (29-age) (cs.map (setLane 1))).eval 1 < 2^128 := by
    rw [jointEval]
    exact safeLane _ _ sz ok
  unfold laneWord
  rw [← jointEval, polynomial_limb _ _ fit]
  by_contra hn
  obtain ⟨i,j,hij,h⟩ := lane_series (29-age) cs same (29*y+x) hn
  omega

#print axioms laneWord_zero
open Paired WideFinal

private theorem highLane_zero {n x y : ℕ} (hn : n ≤ 28) (hx : x ≤ 28) (h : n < x+y) :
    highLane n x y = 0 := by
  unfold highLane
  refine laneWord_zero _ _ _ _ ?_ hx ?_ ?_ ?_
  · simpa [span] using hn
  · simp
  · simp
  · simpa [span] using h

theorem coldRows_zero {q : ℕ} (hq : q ≤ 28) (d : Fin 4) (w : Window)
    (i j : ℕ) (hi : i ≤ 28) (out : q-w.k-w.x < i+j) :
    coldRows q d w 0 0 i j = 0 := by
  rw [← WideFinal.coldEq]
  exact Nat.eq_zero_of_le_zero ((coldLaneStrong q hq d w i j).trans
    (highLane_zero (by omega) hi out).le)

theorem hotRows_zero {q : ℕ} (hq : q ≤ 28) (d : Fin 4) (w : Window)
    (t k : ℕ) (hw : w.x ≤ 28) (ht : t ≤ 28) (out : w.x < t+k) :
    hotRows q d w 0 0 t k = 0 ∧ quietRows q d w 0 0 t k = 0 := by
  have z := highLane_zero hw ht out
  rw [← WideFinal.hotEq, ← WideFinal.quietEq]
  exact ⟨Nat.eq_zero_of_le_zero ((hotLaneStrong q hq d w t k false).trans z.le),
    Nat.eq_zero_of_le_zero ((hotLaneStrong q hq d w t k true).trans z.le)⟩

#print axioms coldRows_zero
#print axioms hotRows_zero
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
