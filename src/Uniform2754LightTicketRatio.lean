import Uniform2754LightTicketPrice

/-! UNTESTED. Use the raw numerator and denominator as the ticket
fraction. This skips rational reduction and the witness cross products.
The input index b is in bill order, opposite to ticket order. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2200000

def ticketRatio (u q : ℕ) (L : Window → ℕ) (p : ℕ → Menu)
    (ordinary : ℕ → Window → ℕ) (wild : ℕ → ℕ → ℕ) (b : ℕ) : ℕ × ℕ :=
  if b = 7 then
    (prefixAmount q (ordinary 6) (wild 6) L, 2^(192+144))
  else if b = 0 then
    (ticketRoot u q (p 6), u^q * advanceUnit u 0 q (H q))
  else
    (prefixAmount q (ordinary (b-1)) (wild (b-1)) (ticketPrice u b q (p (6-b))),
      2^192 * advanceUnit u b q (H q))

theorem ticketCharge_ratio (u q : ℕ) (L : Window → ℕ) (p : ℕ → Menu)
    (ordinary : ℕ → Window → ℕ) (wild : ℕ → ℕ → ℕ) (a : ℕ) (ha : a < 8) :
    ticketCharge u q L p (fun r => ticketRatio u q L p ordinary wild (7-r))
      ordinary wild a = true := by
  rw [ticketCharge]
  by_cases h : a = 0
  · rw [if_pos h, decide_eq_true_eq, ticketRatio, if_pos (show (7:ℕ)-0 = 7 by decide)] <;> exact le_rfl
  rw [if_neg h]
  by_cases r : a = 7
  · rw [if_pos r, decide_eq_true_eq, ticketRatio, if_neg (show (7:ℕ)-7 ≠ 7 by decide),
      if_pos (show (7:ℕ)-7 = 0 by decide)] <;> exact le_rfl
  rw [if_neg r, decide_eq_true_eq, ticketRatio, if_neg (show 7-a ≠ 7 by omega),
    if_neg (show 7-a ≠ 0 by omega), show 6-(7-a) = a-1 by omega] <;> exact le_rfl

theorem ticketRatio_pos (i : Fin 3) (q : ℕ) (L : Window → ℕ) (p : ℕ → Menu)
    (ordinary : ℕ → Window → ℕ) (wild : ℕ → ℕ → ℕ) (b : ℕ) (hb : b < 8) :
    0 < (ticketRatio (Event.width i) q L p ordinary wild b).2 := by
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  have pos : 0 < Event.width i := by unfold Width at hu; omega
  have unit (k : ℕ) (hk : k < 8) : 0 < advanceUnit (Event.width i) k q (H q) := by
    have hd := (Paired.validUnit hu (show k < 11 by omega)).1
    have hr : 0 < radix k := by unfold radix; split_ifs <;> decide
    unfold advanceUnit Paired.Duty.Numeric.scale H S
    positivity
  unfold ticketRatio
  split
  · exact pow_pos (show (0:ℕ) < 2 by decide) _
  split
  · exact Nat.mul_pos (pow_pos pos _) (unit 0 (by decide))
  · exact Nat.mul_pos (pow_pos (show (0:ℕ) < 2 by decide) _) (unit b hb)

#print axioms ticketCharge_ratio
#print axioms ticketRatio_pos
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
