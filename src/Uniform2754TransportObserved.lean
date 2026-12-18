import Uniform2754TransportRootBits
import Uniform2754TransportQueueSiteAnswers
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 550
variable {K S : Type} [Fintype K] [DecidableEq K]
variable (w : Layout K) (a : K → Accepted) (u : Setup K S)

def reducedAt (x : K × Coord → Label) (T : Table) (r : Read Half) :=
  label (T ((w.build a u).cell x r))

def observes (x : K × Coord → Label) (T : Table) : Prop :=
  (∀ j, w.reducedAt a u x T (w.addr a j) = x j) ∧
  ∀ r ∈ w.domain a u, output (w.hidden a) r (w.reducedAt a u x T r) =
    output (w.hidden a) r (u.fixed r)

variable (covers : ∀ j, w.addr a j ∈ w.logAt a u u.fixed)
set_option linter.constructorNameAsVariable false in
theorem group_iff {x : K × Coord → Label} (hx : x ∈ box (w.build a u).excluded) (T : Table) :
    T ∈ Slice.group (w.refined a u covers) x ↔ w.observes a u x T := by
  have point (b : w.Refinement a u) :
      T ∈ (w.refined a u covers b).cells x ↔
      ∀ r ∈ w.logAt a u u.fixed, w.reducedAt a u x T r =
        evalTag x (w.tag a (w.refineAt a u b) r) := by
    rw [Slice.agrees (w.refined a u covers b) (x:=x) (a:=T) hx]
    change (∀ r ∈ w.logAt a u (w.refineAt a u b), w.reducedAt a u x T r =
      evalTag x (w.tag a (w.refineAt a u b) r)) ↔ _
    rw [w.unchanged_log]
  rw [Slice.group,mem_biUnion]
  constructor
  · rintro ⟨b,_,h⟩
    rw [point] at h
    constructor
    · intro j
      specialize h _ (covers j)
      rw [w.marked] at h
      exact h
    · intro r hr
      obtain ⟨hm,hn⟩ := (w.ordinary_iff a _ r).mp (List.mem_toFinset.mp hr)
      rw [h r hm,w.unmarked a _ hn]
      simp only [evalTag,refineAt,dif_pos hr]
      exact b.property ⟨r,hr⟩
  · rintro ⟨hm,ho⟩
    let b : w.Refinement a u := ⟨fun r => w.reducedAt a u x T r.val,
      fun r => ho r.val r.property⟩
    refine ⟨b,mem_univ _,?_⟩
    rw [point]
    intro r hr
    by_cases e : ∃ j, w.addr a j = r
    · obtain ⟨j,rfl⟩ := e
      rw [w.marked]
      exact hm j
    · have hn := not_exists.mp e
      have hd : r ∈ w.domain a u := List.mem_toFinset.mpr
        ((w.ordinary_iff a _ r).mpr ⟨hr,hn⟩)
      rw [w.unmarked a _ hn]
      simp only [evalTag,refineAt,dif_pos hd,b]

#print axioms group_iff
end
end Uniform2754.Menu.Transport.QueueSite.Layout
