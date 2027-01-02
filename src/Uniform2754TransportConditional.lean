import Uniform2754TransportRootBits
import Uniform2754TransportQueueSiteAnswers
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 2000000
section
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

variable {K S : Type} [Fintype K] [DecidableEq K]
variable (w : Layout K) (a : K → Accepted) (u : Setup K S)

def part (x : K × Coord → Label) : Finset Table :=
  univ.filter (w.observes a u x)
def event : Finset Table := (box (w.build a u).excluded).biUnion (w.part a u)

set_option linter.constructorNameAsVariable false in
theorem observed_law
    (base : ∀ x y, u.base x = u.base y)
    (valid : ∀ r ∈ w.requests a u (original (w.build a u)), w.legitimate a r)
    (askedAll : ∀ p, examined a p → w.read p ∈ w.requests a u (original (w.build a u)))
    (T : Table) (ht : w.FromTable a u T)
    (record : ∀ r ∈ w.domain a u, output (w.hidden a) r (w.answer a u T r) =
      output (w.hidden a) r (u.fixed r))
    {x : K × Coord → Label} (hx : x ∈ box (w.build a u).excluded) :
    Slice.prob (w.part a u x) / Slice.prob (w.event a u) =
      ∏ j, mass (x j) / norm ((w.build a u).excluded j) := by
  have covers := w.covered a u valid askedAll
  have eq (y) (hy : y ∈ box (w.build a u).excluded) :
      w.part a u y = Slice.group (w.refined a u covers) y := by
    ext t
    simp only [w.group_iff a u covers hy t,part,mem_filter,mem_univ,true_and]
  have union : w.event a u =
      (box (w.build a u).excluded).biUnion (Slice.group (w.refined a u covers)) :=
    Finset.biUnion_congr rfl eq
  have hp : 0 < Slice.prob (w.event a u) := by
    have witness : T ∈ w.event a u := by
      rw [event,mem_biUnion]
      refine ⟨original (w.build a u),admitted _,?_⟩
      simp only [part,mem_filter,mem_univ,true_and]
      exact ⟨w.actual_mark a u T ht,record⟩
    exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨T,witness⟩)) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [union] at hp ⊢
  rw [eq x hx]
  exact w.refined_law a u base covers hx hp

#print axioms observed_law
end
end Uniform2754.Menu.Transport.QueueSite.Layout
