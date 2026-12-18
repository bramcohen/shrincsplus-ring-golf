import Uniform2754TransportVariants
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {K S : Type} [Fintype K] [DecidableEq K]
variable (w : Layout K) (a : K → Accepted) (u : Setup K S)

/-- Only vary ordinary first reads, preserving the value seen by the control. -/
def domain := (w.ordinary a (w.logAt a u u.fixed)).toFinset

abbrev Refinement := {f : ↥(w.domain a u) → Label //
  ∀ r, output (w.hidden a) r.val (f r) = output (w.hidden a) r.val (u.fixed r.val)}

def refineAt (f : w.Refinement a u) (r : Read Half) : Label :=
  if h : r ∈ w.domain a u then f.val ⟨r,h⟩ else u.fixed r

omit [DecidableEq K] in
theorem unchanged_log (f : w.Refinement a u) :
    w.logAt a u (w.refineAt a u f) = w.logAt a u u.fixed := by
  let v := change u (w.refineAt a u f)
  let x := original (w.build a u)
  have he : ∀ r, (w.build a v).visible x r = (w.build a u).visible x r := by
    intro r
    rw [w.visibleAt,w.visibleAt]
    by_cases h : ∃ j, w.addr a j = r
    · obtain ⟨j,rfl⟩ := h
      rw [w.marked,w.marked]
    · rw [w.unmarked a _ (not_exists.mp h),w.unmarked a _ (not_exists.mp h)]
      change output _ r (w.refineAt a u f r) = output _ r (u.fixed r)
      unfold refineAt
      split
      · exact f.property ⟨r,by assumption⟩
      · rfl
  exact congrArg Prod.snd (run_eq (k:=(w.build a u).keys x) (l:=(w.build a u).keys x)
    (fun _ _ => Iff.rfl) u.ctrl he u.fuel u.start [])

omit [DecidableEq K] in
theorem differs (b c : w.Refinement a u) (ne : b ≠ c) :
    ∃ r ∈ w.logAt a u (w.refineAt a u b), r ∈ w.logAt a u (w.refineAt a u c) ∧
      (∀ j, w.addr a j ≠ r) ∧ w.refineAt a u b r ≠ w.refineAt a u c r := by
  rw [w.unchanged_log,w.unchanged_log]
  by_contra no
  apply ne
  apply Subtype.ext
  funext r
  have hr := (w.ordinary_iff a _ r.val).mp (List.mem_toFinset.mp r.property)
  by_contra h
  apply no
  refine ⟨r.val,hr.1,hr.1,hr.2,?_⟩
  simpa only [refineAt,dif_pos r.property] using h

omit [DecidableEq K] in
theorem allCover (covers : ∀ j, w.addr a j ∈ w.logAt a u u.fixed) :
    ∀ b j, w.addr a j ∈ w.logAt a u (w.refineAt a u b) := by
  intro b j
  rw [w.unchanged_log]
  exact covers j

def refined (covers : ∀ j, w.addr a j ∈ w.logAt a u u.fixed) :=
  w.family a u (w.refineAt a u) (w.allCover a u covers)

theorem refined_law (base : ∀ x y, u.base x = u.base y)
    (covers : ∀ j, w.addr a j ∈ w.logAt a u u.fixed)
    {x : K × Coord → Label} (hx : x ∈ box (w.build a u).excluded)
    (hp : 0 < Slice.prob ((box (w.build a u).excluded).biUnion (Slice.group (w.refined a u covers)))) :
    Slice.prob (Slice.group (w.refined a u covers) x) /
      Slice.prob ((box (w.build a u).excluded).biUnion (Slice.group (w.refined a u covers))) =
      ∏ j, mass (x j) / norm ((w.build a u).excluded j) :=
  w.variants a u (w.refineAt a u) (w.allCover a u covers) (w.differs a u) base hx hp

#print axioms refined_law
end
end Uniform2754.Menu.Transport.QueueSite.Layout
