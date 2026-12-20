import Uniform2754HighSourceOrderedEventOrdSourcePinPrice
import Uniform2754HighSourceOrderedEventOrdSourcePinSkip
import Uniform2754HighSourceOrderedEventOrdSourceDropDates
import Uniform2754HighSourceOrderedEventOrdSourcePadDays

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

/-- Whole block starting at or before the pin and ending at or after it. -/
theorem pin_block {u : Fin 3} {r : Ticket} {c : Code.Clock} {G : ℕ} {b : Bits G}
    (hb : targetBits u r c.j G = b) (age z : ℕ) (ha : age ≤ 6) (hz : z ≤ 64)
    (R : Days4 (2^48)) (hzero : ∀ d, (R d).low = 0)
    (hr : ∀ (d : Fin 4), c.rate d.val ⟨age,1024+z,2^G+encode G b,G⟩ false ≤ (R d).resolve)
    (hj : ∀ (d : Fin 4), c.rate d.val ⟨age,1024+z,2^G+encode G b,G⟩ true ≤ (R d).arrive)
    {f : Value} (hf : Marker.Good f) (hc : Complementary f) (x : Res) (n : ℕ)
    (hs : 4*c.b ≤ c.j+1+age) (he : c.j+1+age ≤ 4*c.b+4) (ht : 4*c.b+4 ≤ 46) :
    VisitBound.weight (occupied u r c.j (age,z))
      (fun s => journal u r s f n (4*c.b) x [0,1,2,3]) ≤
      probability (occupied u r c.j (age,z)) *
        roll (Markers.schedule (by decide) R) f [0,1,2,3] .active x n := by
  rw [pin_skip u r c.j age z ha hz _ hs he]
  let ds : List (Fin 4) := [0,1,2,3]
  let m := c.j+1+age-4*c.b
  have hd : ds.Nodup := by unfold ds; decide
  have hl := consecutive_drop _ _ m _ (block_days (4*c.b))
  have em : 4*c.b+m = c.j+1+age := Nat.add_sub_of_le hs
  rw [em] at hl
  apply le_trans (pin_price hb age z (by omega) (by omega) R hzero hr hj hf hc x n
    (ds.drop m) hd.drop hl ht (by simp [ds,m]; omega))
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  exact pad_dates _ (by intro d; simp [Markers.schedule,Units.rate,hzero]) hf
    (List.drop_suffix m ds) x n

#print axioms pin_block
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
