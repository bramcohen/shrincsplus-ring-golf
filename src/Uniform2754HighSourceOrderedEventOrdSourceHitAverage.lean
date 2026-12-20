import Uniform2754HighSourceOrderedEventOrdSourceImageWeight
import Uniform2754HighSourceOrderedEventOrdSourceHitWeight
import Uniform2754HighSourceOrderedEventOrdSourceLast

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple

def pathCode (u : Fin 3) (f : FrameOf) (a k : ℕ) (s : Ticket) :=
  encode k (turned f (Event.path u s) a k)

theorem hit_average (u : Fin 3) (f : FrameOf) {a k : ℕ} (hi : a+k ≤ 46)
    (H : Ticket → Prop) (stable : ∀ s, H s → ∀ b : Bits k, H (Wide.replace s a b))
    {z : ℕ} (hz : z < 2049) (hk : k ≤ 10) (d : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    VisitBound.weight H (fun s => hitWeight z (2^d+1) (pathCode u f a k s) x d) ≤
      probability H * physical d k z x := by
  rw [physical_avg hz hk]
  refine image_weight u hi H (pathCode u f a k)
    (fun i => hitWeight z (2^d+1) i x d) stable (fun _ _ => small k _) ?_ ?_
  · intro s t _ _ he
    exact read_inj f (Event.path u s) (Event.path u t) a k false he (by simp)
  intro i
  unfold hitWeight
  split_ifs <;> positivity

#print axioms hit_average
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
