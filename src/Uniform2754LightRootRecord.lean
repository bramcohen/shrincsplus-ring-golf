import Uniform2754LightRecordPrice

/-! UNTESTED. Stage zero starts from the full binomial distribution.
Combine all four final menus before applying the six-stage estimate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward.RoundedRates Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

def rootNumerator (u q : ℕ) (p : Menu) :=
  ∑ l ∈ range (q+1), q.choose l * ((u-1)^(q-l) *
    recordPrice u 0 q p (Paired.Duty.start (Reuse.origin l)))

private theorem rootTicket_sum (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) :
    (∑ d : Fin 4, finalTicket D R i q e t d 7) =
      ((∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) *
        walk 5 (Event.width i) q (fourFast R i q) 7 false false
          (Paired.Duty.start (Reuse.origin l))) : ℕ) : ℚ) /
        ((Event.width i)^q * deckUnit R i q 0 : ℕ) := by
  rw [← rootSum_four R i q, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [finalTicket, if_pos rfl]

theorem rootTicket_record (D : Books) (i : Fin 3) (q e t : ℕ) (p : Menu)
    (hu : Event.width i ≤ 64) (hq : q ≤ 28)
    (chainBound : ∀ h v, domain q v →
      (3999 * 999^6 * H q) *
          slicedRoll 5 (Event.width i) q (fourFast gridUnit i q) 6 h true v ≤
        (4000 * 1000^6 * rollUnit (Event.width i) q (rowUnit gridUnit q) 6) *
          P q p h true v)
    (x : ℕ × ℕ) (pos : 0 < x.2)
    (record : rootNumerator (Event.width i) q p * x.2 ≤
      x.1 * ((Event.width i)^q * advanceUnit (Event.width i) 0 q (H q))) :
    (∑ d : Fin 4, finalTicket D gridUnit i q e t d 7) ≤
      ((x.1 : ℚ) / x.2) * (4000 / 3999 * (1000 / 999)^6) := by
  rw [rootTicket_sum]
  have unit : deckUnit gridUnit i q 0 =
      advanceUnit (Event.width i) 0 q (rollUnit (Event.width i) q (rowUnit gridUnit q) 6) := rfl
  by_cases hz : (Event.width i)^q * deckUnit gridUnit i q 0 = 0
  · rw [hz, Nat.cast_zero, div_zero]
    positivity
  have hp := Nat.pos_of_ne_zero hz
  rw [unit] at hp ⊢
  refine recordScale _ _ _ 6 _ _ _ _ x pos hp ?_ record
  rw [rootNumerator, mul_sum, mul_sum]
  refine sum_le_sum fun l hl => ?_
  have hv : domain q (Paired.Duty.start (Reuse.origin l)) := by
    have he := mem_range.mp hl
    simp [domain, Reuse.Later.valid, Paired.Duty.start, Reuse.origin] <;> omega
  rw [walkEq 5 _ _ _ (by decide) hu hq 7 false false _ hv.1, slicedRoll,
    recordPrice_eq]
  rw [mul_left_comm (3999 * 999^6 * H q), mul_left_comm (4000 * 1000^6 * _)]
  refine Nat.mul_le_mul_left _ ?_
  rw [mul_left_comm (3999 * 999^6 * H q), mul_left_comm (4000 * 1000^6 * _)]
  exact Nat.mul_le_mul_left _ (lift_pass chainBound false false _ hv)

#print axioms rootTicket_record
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
