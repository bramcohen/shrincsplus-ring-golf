import Uniform2754LightFeeCore

/-! UNTESTED. A single table of mask coefficients serves both the low
ranks and their combined tail. Only the rank weights change. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
noncomputable section
set_option maxHeartbeats 2400000

abbrev GroupDigits := Finset (Fin 4) → ℕ → ℕ → ℕ → ℕ

def GroupDigitsBound (r q : ℕ) (d : Fin 4) (b lim : ℕ) (m : Finset (Fin 4))
    (G : GroupDigits) : Prop :=
  ∀ v D j a, D ≤ b → D+a ≤ q → j ≤ q →
    (if r = 0 then integerGroup q d b lim m v D j a
      else integerGroupG r q d b lim m v D j a) ≤ G v D j a

def groupDot (G : GroupDigits) (D j a : ℕ) (w : Finset (Fin 4) → ℕ) :=
  ∑ v, w v * G v D j a

variable {r q : ℕ} {d : Fin 4} {b lim : ℕ} {m : Finset (Fin 4)} {G : GroupDigits}

theorem joinedGroup_le_dot (ok : GroupDigitsBound r q d b lim m G)
    (D j a : ℕ) (w : Finset (Fin 4) → ℕ) (hd : D ≤ b) (ha : D+a ≤ q) (hj : j ≤ q) :
    joinedGroup r q d b lim m D j a w ≤ groupDot G D j a w := by
  rw [joinedGroupEq, groupDot]
  exact sum_le_sum fun v _ => Nat.mul_le_mul_left _ (ok v D j a hd ha hj)

theorem coreRow_le_dot (s p D gap c : ℕ) (w : Finset (Fin 4) → ℕ)
    (ok : GroupDigitsBound r q d b (laneLimit q (s+p)) m G)
    (hs : s+b ≤ q) (hd : D ≤ b) :
    coreRow r q d m b s p D gap c w ≤
      ∑ a ∈ range (q-s-b+1), ∑ j ∈ range (q+1),
        groupDot G D j a w * (D.factorial * (q-s-b).descFactorial a) *
          laneCore q gap (D+a) c j := by
  unfold coreRow
  refine sum_le_sum fun a ha => sum_le_sum fun j hj => ?_
  rw [mem_range] at ha hj
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (joinedGroup_le_dot ok D j a w hd (by omega) (by omega)))

theorem highRow_le_dot (s p D : ℕ) (w : Finset (Fin 4) → ℕ)
    (ok : GroupDigitsBound r q d b (laneLimit q (s+p)) m G)
    (hs : s+b ≤ q) (hd : D ≤ b) :
    highRow r q d m b s p D w ≤
      ∑ a ∈ range (q-s-b+1),
        groupDot G D 0 a w * (D.factorial * (q-s-b).descFactorial a) *
          (denominator 0 * 2048^(4*q-(D+a))) := by
  unfold highRow
  refine sum_le_sum fun a ha => ?_
  rw [mem_range] at ha
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (joinedGroup_le_dot ok D 0 a w hd (by omega) (Nat.zero_le _)))

#print axioms coreRow_le_dot
#print axioms highRow_le_dot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
