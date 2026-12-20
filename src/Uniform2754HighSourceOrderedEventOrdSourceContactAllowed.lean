import Uniform2754HighSourceOrderedEventOrdSourceOffsite
import Uniform2754HighSourceOrderedEventOrdSourcePaymentCode

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple

theorem contact_allowed {u : Fin 3} {r s : Ticket} {j d x k G : ℕ} {w : Bits G}
    (hw : targetBits u r j G = w) (hp : occupied u r j (d,x) s)
    {arrive : Bool} (hh : offEvent u r (j+1+d+k) arrive s) :
    allowed (2^G+encode G w) G (d+k) (1024+x) (2^k) arrive := by
  let f := firstFrame u r j
  let c := f.turnBit ((Event.path u r).dir (j+1+(d+k)))
  have hc : f.turnBit (if arrive then c else !c) =
      (if arrive then (Event.path u r).dir (j+1+(d+k)) else !(Event.path u r).dir (j+1+(d+k))) := by
    unfold c
    cases hf : f.reverse <;> cases arrive <;> simp [FrameOf.turnBit,hf]
  obtain ⟨hn,b,he,_⟩ := off_reaches _ _ _ _ s hh
  have hs : f.atSite d ((Event.path u s).site (j+1+d)) (1024+x) := by
    simpa only [occupied,Nat.cast_add,Nat.cast_ofNat] using hp
  have hm := contact_mem hs (target_location u r j (d+k)) c b arrive
    (by rw [Nat.add_assoc (j+1) d k] at hn ⊢; exact hn)
    (by rw [hc]; rw [Nat.add_assoc (j+1) d k] at he ⊢; exact he)
  have ht := target_compatible hw (d+k)
  unfold targetChild at ht
  rw [prefix_next] at ht
  exact allowed_of_hit ht arrive (mem_range.mp (mem_filter.mp hm).1) (mem_filter.mp hm).2

#print axioms contact_allowed
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
