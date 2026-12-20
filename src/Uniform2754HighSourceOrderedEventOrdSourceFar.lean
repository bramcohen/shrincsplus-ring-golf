import Uniform2754HighSourceOrderedEventOrdSourcePinOff
import Uniform2754HighSourceOrderedEventOrdPositiveGap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple

theorem pin_far (u : Fin 3) (r : Ticket) (j age x : ℕ) (ha : age ≤ 6)
    (hx : x ≤ 64) (s : Ticket) (h : occupied u r j (age,x) s)
    {w : ℕ} (hw : w ≤ 9) : ¬gap u r s (j+1+age) w := by
  rintro ⟨e,q,he,hq⟩
  have ht := target_location u r j age
  have hp : 2^age ≤ (64 : ℕ) := Nat.pow_le_pow_right (by decide) ha
  have hb : (2 : ℤ)^w ≤ 512 := pow_le_pow_right₀ (by norm_num) hw
  have hn := small age (turned (firstFrame u r j) (Event.path u r) (j+1) age)
  unfold occupied at h
  dsimp only at h
  unfold FrameOf.atSite Geometry.same Geometry.orient at h ht
  unfold prefixValue at ht
  unfold DepartedGeo.off at he
  cases hf : (firstFrame u r j).reverse <;>
    simp only [hf,Bool.false_eq_true,if_false,if_true] at h ht <;> omega

#print axioms pin_far
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
