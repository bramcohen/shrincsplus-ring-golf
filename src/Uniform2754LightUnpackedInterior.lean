import Uniform2754LightUnpackedDeck

/-! UNTESTED. The denominator still scales the prefix counts by
2^192, but no count has to fit in a 192-bit field. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

theorem unpacked_interior (D : Books) (i : Fin 3) (q e t a : ℕ)
    (ha : 1 ≤ a) (ha6 : a ≤ 6) (p : Menu) (hq : q ≤ 28)
    (chainBound : ∀ h w, domain q w →
      (3999 * 999^(a-1) * H q) *
          slicedRoll 5 (Event.width i) q (fourFast gridUnit i q) (a-1) h true w ≤
        (4000 * 1000^(a-1) * rollUnit (Event.width i) q (rowUnit gridUnit q) (a-1)) *
          P q p h true w)
    (x : ℕ × ℕ) (pos : 0 < x.2)
    (record : interiorNumerator (Event.width i) (7-a) q p
      (Reuse.prescribed D (Event.width i) q e t (7-a-1)) * x.2 ≤
      x.1 * (2^192 * advanceUnit (Event.width i) (7-a) q (H q))) :
    (∑ d : Fin 4, slicedEvent 5 D gridUnit i q e t d a) ≤
      ((x.1 : ℚ) / x.2) * (4000 / 3999 * (1000 / 999)^(a-1)) := by
  let b : Fin 11 := ⟨7-a, by omega⟩
  have hb : b.val < 7 := by change 7-a < 7; omega
  have unit : deckUnit gridUnit i q b =
      advanceUnit (Event.width i) (7-a) q (rollUnit (Event.width i) q (rowUnit gridUnit q) (a-1)) := by
    simp only [b, deckUnit, if_neg (show 7-a ≠ 7 by omega), show 7-((7-a)+1) = a-1 by omega]
  simp only [slicedEvent, if_neg (show a ≠ 7 by omega)]
  rw [← Finset.sum_div, ← Nat.cast_sum, unit]
  by_cases hz : 2^192 * advanceUnit (Event.width i) (7-a) q
      (rollUnit (Event.width i) q (rowUnit gridUnit q) (a-1)) = 0
  · rw [hz, Nat.cast_zero, div_zero]
    positivity
  refine recordScale (Event.width i) (7-a) q (a-1) (2^192) _ _ _ x pos
    (Nat.pos_of_ne_zero hz) ?_ record
  rw [sum_comm, interiorNumerator, mul_sum, mul_sum]
  refine sum_le_sum fun s hs => ?_
  have hw : domain q (Paired.Duty.start s) := by
    obtain ⟨hv, h1, h2, h3, hx, hy, hz'⟩ :=
      (mem_image_start q _).mp (mem_image_of_mem Paired.Duty.start hs)
    exact ⟨hv, by omega, by omega, by omega, hx, hy, hz'⟩
  have decks := unpacked_deck gridUnit i q b s hb hq hw
  rw [show 7-(b.val+1) = a-1 by change 7-((7-a)+1) = a-1; omega] at decks
  have hu : Event.width i ≤ 64 := by fin_cases i <;> decide
  rw [← mul_sum, mul_left_comm (3999 * 999^(a-1) * H q), mul_left_comm (4000 * 1000^(a-1) * _)]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ decks).trans
    (recordPrice_bound i q (7-a) (a-1) p hu hq chainBound _ hw))

#print axioms unpacked_interior
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
