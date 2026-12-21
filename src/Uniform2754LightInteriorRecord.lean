import Uniform2754LightRecordPrice
import Uniform2754LightStageSplit
import Uniform2754LightMarkedWindows

/-! UNTESTED. Unpack the stored prefix on interior tickets, combine all four
menus and apply the priced continuation after one first transition. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 32000

def interiorNumerator (u b q : ℕ) (p : Menu) (v : Marked → ℕ) :=
  ∑ s ∈ allMarked q, v s * recordPrice u b q p (Paired.Duty.start s)

theorem interiorTicket_record (D : Books) (i : Fin 3) (q e t a : ℕ)
    (ha : 1 ≤ a) (ha6 : a ≤ 6) (p : Menu)
    (hu : Event.width i ≤ 64) (hq : q ≤ 28)
    (stored : let v := Reuse.prescribed D (Event.width i) q e t (7-a-1); Stored q v (encodeYoung q v))
    (chainBound : ∀ h w, domain q w →
      (3999 * 999^(a-1) * H q) *
          slicedRoll 5 (Event.width i) q (fourFast gridUnit i q) (a-1) h true w ≤
        (4000 * 1000^(a-1) * rollUnit (Event.width i) q (rowUnit gridUnit q) (a-1)) *
          P q p h true w)
    (x : ℕ × ℕ) (pos : 0 < x.2)
    (record : interiorNumerator (Event.width i) (7-a) q p
      (Reuse.prescribed D (Event.width i) q e t (7-a-1)) * x.2 ≤
      x.1 * (2^192 * advanceUnit (Event.width i) (7-a) q (H q))) :
    (∑ d : Fin 4, finalTicket D gridUnit i q e t d a) ≤
      ((x.1 : ℚ) / x.2) * (4000 / 3999 * (1000 / 999)^(a-1)) := by
  let v := Reuse.prescribed D (Event.width i) q e t (7-a-1)
  let b : Fin 11 := ⟨7-a, by omega⟩
  have eq (d : Fin 4) :
      finalTicket D gridUnit i q e t d a =
        (finalStage gridUnit i q d b (encodeYoung q v) : ℚ) /
          (2^192 * deckUnit gridUnit i q b : ℕ) := by
    rw [finalTicket, if_neg (show a ≠ 7 by omega), if_neg (show a ≠ 0 by omega)]
  simp only [eq]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  by_cases hz : 2^192 * deckUnit gridUnit i q b = 0
  · rw [hz, Nat.cast_zero, div_zero]
    positivity
  have hp := Nat.pos_of_ne_zero hz
  have count : 7-((7-a)+1) = a-1 := by omega
  have unit : deckUnit gridUnit i q b =
      advanceUnit (Event.width i) (7-a) q (rollUnit (Event.width i) q (rowUnit gridUnit q) (a-1)) := by
    unfold deckUnit
    rw [if_neg (show b.val ≠ 7 by change 7-a ≠ 7; omega)]
    change advanceUnit _ (7-a) _ (rollUnit _ _ _ (7-((7-a)+1))) = _
    rw [count]
  rw [unit] at hp ⊢
  refine recordScale _ _ _ (a-1) _ _ _ _ x pos hp ?_ record
  have expand := fun d => finalStage_ungrouped_p gridUnit i q d a ha ha6 v hq stored
  change (3999 * 999^(a-1) * H q) *
    (∑ d, finalStage gridUnit i q d ⟨7-a, by omega⟩ (encodeYoung q v)) ≤ _
  simp only [expand]
  rw [ungrouped_four gridUnit i q (7-a) (allMarked q) v
    (fun s => Paired.Duty.start (young s))
    (fun s => incomingWord (Event.width i) (7-a) q (Paired.Duty.start s)), count,
    interiorNumerator, mul_sum, mul_sum]
  refine sum_le_sum fun s hs => ?_
  have hw : domain q (Paired.Duty.start s) := by
    obtain ⟨hv, h1, h2, h3, hx, hy, hz'⟩ :=
      (mem_image_start q _).mp (mem_image_of_mem Paired.Duty.start hs)
    exact ⟨hv, by omega, by omega, by omega, hx, hy, hz'⟩
  rw [mul_left_comm (3999 * 999^(a-1) * H q), mul_left_comm (4000 * 1000^(a-1) * _)]
  exact Nat.mul_le_mul_left _ (recordPrice_bound i q (7-a) (a-1) p hu hq chainBound _ hw)

#print axioms interiorTicket_record
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
