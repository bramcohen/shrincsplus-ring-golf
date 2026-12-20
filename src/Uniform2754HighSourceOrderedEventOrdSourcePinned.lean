import Uniform2754HighSourceOrderedEventOrdSourceLanding
import Uniform2754HighSourceOrderedEventOrdSourceCross
import Uniform2754HighSourceTriple

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple

def reaches (u : Fin 3) (r : Ticket) (t : ℕ) (arrive : Bool) (s : Ticket) :=
  crossing (Event.path u s) t ((Event.path u r).site t)
    (if arrive then (Event.path u r).dir t else !(Event.path u r).dir t) arrive

theorem pinned (u : Fin 3) (r : Ticket) (j d x k : ℕ) (arrive : Bool)
    (hi : j+1+d+(k+arrive.toNat) ≤ 46) :
    probability (fun s => occupied u r j (d,x) s ∧ reaches u r (j+1+d+k) arrive s) ≤
      probability (occupied u r j (d,x)) *
        likelihood (targetChild u r j (d+k)) (1024+x) k arrive := by
  let f := firstFrame u r j
  let c := f.turnBit ((Event.path u r).dir (j+1+(d+k)))
  have h := crossing_bound u (t := j+1) (d := d) (x := 1024+x) (k := k)
    (occupied u r j (d,x)) (fun s hs => by simpa only [occupied,Nat.cast_add,Nat.cast_ofNat] using hs)
    (target_location u r j (d+k)) c arrive hi (by
      intro s hs b
      unfold occupied
      dsimp only
      rw [Wide.start u s _ b le_rfl (by omega)]
      exact hs)
  have hc : f.turnBit (if arrive then c else !c) =
      (if arrive then (Event.path u r).dir (j+1+(d+k)) else !(Event.path u r).dir (j+1+(d+k))) := by
    unfold c
    cases hf : f.reverse <;> cases arrive <;> simp [FrameOf.turnBit,hf]
  change (firstFrame u r j).turnBit _ = _ at hc
  rw [hc] at h
  unfold reaches targetChild
  rw [prefix_next,Nat.add_assoc (j+1) d k]
  simpa only [c,f,Nat.add_assoc] using h

#print axioms pinned
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
