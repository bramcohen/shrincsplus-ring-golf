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

def respond (d : K → Decision) (k : K) : Policy where
  fuel := (d k).fuel
  stop s := (d k).stop s (s.top.examined.map (w.delivered base T k))
  choose s := (d k).choose s (s.top.examined.map (w.delivered base T k))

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
theorem adaptive (hp : p = w.respond base T d)
    {x : K × Coord → Label} {U : Table}
    (hx : x ∈ box (w.reference T base p h s fallback).t.excluded)
    (obs : w.observes (accepted (w.winners T base p h)) (w.study T base p h s fallback) x U) :
    let q := w.respond base U d
    (∀ k, (w.trial U base q k).final = (w.trial T base p k).final) ∧
    (∀ k, (q k).choose (w.trial U base q k).final = (p k).choose (w.trial T base p k).final) ∧
    w.Won U base q := by
  intro q
  let t := w.winners T base p h
  let u := w.study T base p h s fallback
  have reads := w.observed_reads T base p h s fallback obs
  have ok : ∀ j, (marks (accepted t) j).ok (x j) :=
    ((w.build (accepted t) u).clean x).mpr hx
  have view (k : K) (r : State) (v : r.Valid)
      (sub : r.history ⊆ (t k).toAttempt.final.history) :
      r.top.examined.map (w.delivered base U k) = r.top.examined.map (w.delivered base T k) := by
    apply List.map_congr_left
    intro o ho
    exact w.same_offer base T p h s fallback hx obs k o
      (((t k).valid.offers o).mp (sub ((v.offers o).mpr ho)))
  have same (k : K) : (w.trial U base q k).final = (w.trial T base p k).final := by
    have e : (q k).fuel = (p k).fuel := by rw [hp]; rfl
    change (w.chains U base k).walk (q k).stop (q k).fuel start = _
    rw [e]
    refine Chains.replay (w.chains T base k) (p k).stop _ _ _ ?_
      (w.clean_both t u x U reads ok k) _ _ State.initial rfl
    intro r v sub
    have e := view k r v sub
    rw [hp]
    exact congrArg ((d k).stop r) e.symm
  have choice (k : K) :
      (q k).choose (w.trial U base q k).final = (p k).choose (w.trial T base p k).final := by
    rw [same k]
    have eq := view k _ (t k).valid (List.Subset.refl _)
    have hf : (p k).choose = (w.respond base T d k).choose := by rw [hp]
    rw [hf]
    exact congrArg ((d k).choose _) eq
  refine ⟨same,choice,?_,?_⟩
  · intro k
    rw [same k]
    exact (w.clean_both t u x U reads ok k _ (t k).valid (List.Subset.refl _)).2
  · intro k
    rw [choice k,same k]
    exact h.offered k

#print axioms adaptive
#print axioms same_offer
end
end Uniform2754.Menu.Transport.QueueSite.Layout
