import Uniform2754HighSourceOrderedEventOrdSourceLive
import Uniform2754HighSourceOrderedEventOrdSourcePinOff
import Uniform2754HighSourceOrderedEventOrdSourceConsecutive
import Uniform2754HighSourceOrderedEventOrdSourceGroup

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem pin_price {u : Fin 3} {r : Ticket} {c : Code.Clock} {G : ℕ} {b : Bits G}
    (hb : targetBits u r c.j G = b) (age z : ℕ) (ha : age ≤ 9) (hz : z ≤ 1024)
    (R : Days4 (2^48)) (hzero : ∀ d, (R d).low = 0)
    (hr : ∀ (d : Fin 4), c.rate d.val ⟨age,1024+z,2^G+encode G b,G⟩ false ≤ (R d).resolve)
    (hj : ∀ (d : Fin 4), c.rate d.val ⟨age,1024+z,2^G+encode G b,G⟩ true ≤ (R d).arrive)
    {f : Value} (hf : Marker.Good f) (hc : Complementary f) (x : Res) (n : ℕ)
    (ds : List (Fin 4)) (hd : ds.Nodup) (hs : consecutive (4*c.b) (c.j+1+age) ds)
    (ht : 4*c.b+4 ≤ 46) (hu : c.j+1+age+ds.length ≤ 46) :
    VisitBound.weight (occupied u r c.j (age,z))
      (fun s => journal u r s f n (c.j+1+age) x ds) ≤
      probability (occupied u r c.j (age,z)) *
        roll (Markers.schedule (by decide) R) f ds .active x n := by
  refine live_bound u r c age z (2^G+encode G b) G _ ?_ ?_ hf hc x n _ ds hd hs ht hu
    (pin_off u r c.j age z ha hz) ?_
  · intro d
    simp [Markers.schedule,Units.rate,hzero]
  · intro d
    exact schedule_enclosed c _ _ (target_schedule hb age (1024+z)) d (R d)
      (hzero d) (hr d) (hj d)
  intro d hm
  have he := consecutive_mem hs hm
  have hl : ds.length ≤ 4 := by simpa using hd.length_le_card
  unfold live Code.Clock.g Code.Clock.tick
  exact ⟨by omega,by omega,Or.inl (by omega)⟩

#print axioms pin_price
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
