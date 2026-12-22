import Uniform2754LightInteriorRecord

/-! UNTESTED. Before any grouping, compare the sliced continuations
with the fast walk. Sum over owners at the original marked state.
The prefix counts need no digit width bound. -/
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

theorem unpacked_deck (R : ℕ) (i : Fin 3) (q : ℕ) (b : Fin 11) (s : Marked)
    (hb : b.val < 7) (hq : q ≤ 28) (hw : domain q (Paired.Duty.start s)) :
    (∑ d : Fin 4, slicedDeck 5 R i q d b s) ≤
      slicedPass 5 (Event.width i) b.val q (Paired.Duty.start s) false false
        (walk 5 (Event.width i) q (fourFast R i q) (7-(b.val+1))) := by
  let u := Event.width i
  let m := 7-(b.val+1)
  let w := Paired.Duty.start s
  let F : Fin 4 → Paired.Duty.Numeric.Kernel :=
    fun d h _ v => WideFinal.invoice 5 R i q d h false v
  let G : Fin 4 → Paired.Duty.Numeric.Kernel := fun d h _ v => fast 5 R i q d h false v
  have hu : Event.width i ≤ 64 := by fin_cases i <;> decide
  have owner (d : Fin 4) : slicedDeck 5 R i q d b s ≤
      slicedPass 5 u b.val q w false false (walk 5 u q (G d) m) := by
    simp only [slicedDeck, if_neg (ne_of_lt hb)]
    have bound : ∀ h v, domain q v →
        1 * slicedRoll 5 u q (F d) m h true v ≤ 1 * walk 5 u q (G d) m h true v := by
      intro h v hv
      rw [one_mul, one_mul, ← walkEq 5 u q (F d) (by decide) hu hq m h true v hv.1]
      exact walkBound 5 u q (F d) (G d) (fun a x => fastBound 5 R i q d a false x) m h v
    simpa only [one_mul] using lift_pass (u := u) (b := b.val) bound false false w hw
  refine le_of_le_of_eq (sum_le_sum fun d _ => owner d) ?_
  unfold slicedPass
  rw [sum_comm]
  exact sum_congr rfl fun n _ => slicedWalk_four R i q b.val w (incomingWord u b.val q w) n

#print axioms unpacked_deck
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
