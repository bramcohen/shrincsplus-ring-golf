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

private theorem rootUnit_eq (R : ℕ) (i : Fin 3) (q : ℕ) :
    deckUnit R i q 0 =
      advanceUnit (Event.width i) 0 q (rollUnit (Event.width i) q (rowUnit R q) 6) := by
  simp only [deckUnit, Fin.val_zero, if_neg (show (0:ℕ) ≠ 7 by decide),
    show (7:ℕ)-(0+1) = 6 by decide]

private theorem rootWalk_step (u q m A B : ℕ) (F : Paired.Duty.Numeric.Kernel)
    (p : Menu) (hu : u ≤ 64) (hq : q ≤ 28)
    (step : ∀ h v, domain q v → A * slicedRoll 5 u q F m h true v ≤ B * P q p h true v)
    (v : Window) (hv : domain q v) :
    A * walk 5 u q F (m+1) false false v ≤ B * recordPrice u (7-(m+1)) q p v := by
  rw [walkEq 5 u q F (by decide) hu hq (m+1) false false v hv.1, slicedRoll, recordPrice_eq]
  exact lift_pass (u := u) (b := 7-(m+1)) step false false v hv

private theorem binomial_lift (u q A B : ℕ) (F G : Window → ℕ)
    (step : ∀ w, domain q w → A * F w ≤ B * G w) :
    A * (∑ l ∈ range (q+1), q.choose l * ((u-1)^(q-l) * F (Paired.Duty.start (Reuse.origin l)))) ≤
    B * (∑ l ∈ range (q+1), q.choose l * ((u-1)^(q-l) * G (Paired.Duty.start (Reuse.origin l)))) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun l hl => ?_
  have hv : domain q (Paired.Duty.start (Reuse.origin l)) := by
    have he := mem_range.mp hl
    simp [domain, Reuse.Later.valid, Paired.Duty.start, Reuse.origin] <;> omega
  rw [mul_left_comm A, mul_left_comm B]
  refine Nat.mul_le_mul_left _ ?_
  rw [mul_left_comm A, mul_left_comm B]
  exact Nat.mul_le_mul_left _ (step _ hv)

private theorem rootScale (u q V ticket raw : ℕ) (x : ℕ × ℕ) (pos : 0 < x.2)
    (bound : (3999 * 999^6 * H q) * ticket ≤ (4000 * 1000^6 * V) * raw)
    (record : raw * x.2 ≤ x.1 * (u^q * advanceUnit u 0 q (H q))) :
    (ticket : ℚ) / (u^q * advanceUnit u 0 q V : ℕ) ≤
      ((x.1 : ℚ) / x.2) * (4000 / 3999 * (1000 / 999)^6) := by
  by_cases hz : u^q * advanceUnit u 0 q V = 0
  · rw [hz, Nat.cast_zero, div_zero]
    positivity
  exact recordScale u 0 q 6 (u^q) V ticket raw x pos (Nat.pos_of_ne_zero hz) bound record

private theorem rootWalk_bound (u q A B : ℕ) (F : Paired.Duty.Numeric.Kernel)
    (p : Menu) (hu : u ≤ 64) (hq : q ≤ 28)
    (step : ∀ h v, domain q v → A * slicedRoll 5 u q F 6 h true v ≤ B * P q p h true v) :
    A * (∑ l ∈ range (q+1), q.choose l * ((u-1)^(q-l) *
      walk 5 u q F 7 false false (Paired.Duty.start (Reuse.origin l)))) ≤ B * rootNumerator u q p :=
  binomial_lift u q A B (walk 5 u q F 7 false false) (recordPrice u 0 q p)
    (rootWalk_step u q 6 A B F p hu hq step)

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
  rw [rootTicket_sum D gridUnit i q e t, rootUnit_eq gridUnit i q]
  exact rootScale (Event.width i) q (rollUnit (Event.width i) q (rowUnit gridUnit q) 6)
    _ (rootNumerator (Event.width i) q p) x pos
    (rootWalk_bound (Event.width i) q (3999 * 999^6 * H q)
      (4000 * 1000^6 * rollUnit (Event.width i) q (rowUnit gridUnit q) 6)
      (fourFast gridUnit i q) p hu hq chainBound) record

#print axioms rootTicket_record
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
