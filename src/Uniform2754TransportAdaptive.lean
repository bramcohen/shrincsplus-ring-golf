import Uniform2754TransportOffers
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 550
variable {K : Type} (w : Layout K) (base : Base) (T : Table)
def delivered (k : K) (v : Half × Half) : Label :=
 let key := Wire.Root.mk (w.pos k) (w.owner k)
  (encode ((w.hchain T base k false).atDegree 0 v.1))
  (encode ((w.hchain T base k true).atDegree 0 v.2))
 truncate (label (T ⟨key.packet,key.bound⟩))
structure Decision where
 stop : State → List Label → Bool
 choose : State → List Label → Half × Half
 fuel : ℕ
variable [Fintype K] [DecidableEq K] (p : K → Policy)
 (h : w.Won T base p) (s : Schedule w (w.winners T base p h))
 (fallback : Field → Half → Label)
theorem same_offer {x : K × Coord → Label} {U : Table}
  (hx : x ∈ box (w.reference T base p h s fallback).t.excluded)
  (obs : w.observes (accepted (w.winners T base p h)) (w.study T base p h s fallback) x U)
  (k : K) (v : Half × Half) (hv : v ∈ (w.trial T base p k).final.top.examined) :
  w.delivered base U k v = w.delivered base T k v := by
 let t := w.winners T base p h
 let a := accepted t
 let u := w.study T base p h s fallback
 have seen : Event.offer v ∈ (t k).toAttempt.final.history :=
  ((t k).valid.offers v).mpr hv
 have acceptedEq := (w.reveal_offer t s base fallback u.fixed seen hx obs).2 T _
  (admitted _) (w.observed_start T base p h s fallback)
 have reads := w.observed_reads T base p h s fallback obs
 have l : v.1 ∈ ((a k).low false).examined := (a k).half_mem hv false
 have r : v.2 ∈ ((a k).low true).examined := (a k).half_mem hv true
 have lt : (w.hchain U base k false).atDegree 0 v.1 =
   (w.hchain T base k false).atDegree 0 v.1 :=
  w.transformed_h a u x U reads k false v.1 l 0
 have rt : (w.hchain U base k true).atDegree 0 v.2 =
   (w.hchain T base k true).atDegree 0 v.2 :=
  w.transformed_h a u x U reads k true v.2 r 0
 unfold delivered
 rw [lt,rt]
 have left (z : K × Coord → Label) :
   (w.build a u).cell z (w.offer k v) =
   (⟨(Wire.Root.mk (w.pos k) (w.owner k)
     (encode ((w.hchain T base k false).atDegree 0 v.1))
     (encode ((w.hchain T base k true).atDegree 0 v.2))).packet,Wire.Root.bound _⟩ : Cell) := by
  apply Fin.ext
  simp only [Prefix.cell,Prefix.keys,offer,packet,root_input]
  rfl
 change truncate (w.reducedAt a u x U (w.offer k v)) =
  truncate (w.reducedAt a u (original (w.build a u)) T (w.offer k v)) at acceptedEq
 unfold reducedAt at acceptedEq
 rw [left,left] at acceptedEq
 exact acceptedEq
variable (d : K → Decision)
#print axioms same_offer
end
end Uniform2754.Menu.Transport.QueueSite.Layout
