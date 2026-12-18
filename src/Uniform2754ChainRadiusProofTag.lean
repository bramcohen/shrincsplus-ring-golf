import Uniform2754SmallDueFactor
import Uniform2754SmallDueShare
import Uniform2754SmallDueSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {w : Window} {r : H → Choice} {m : Mask}

def eraseThree (t : ℕ) := if t=3 then 2 else t
def erased (w : Window) : Window :=
  { w with tx := eraseThree w.tx, ty := eraseThree w.ty, tz := eraseThree w.tz }

omit [Fintype H] [DecidableEq H] in
theorem erase_tag : eraseThree (Refined.tag m r) = tagOf m r := by
  unfold eraseThree Refined.tag tagOf
  split_ifs <;> first | rfl | contradiction

theorem erase_step (q a i t : ℕ) :
    erased (fullStep w q a i t) = fullStep (erased w) q a i (eraseThree t) := by
  by_cases h : min w.y (q-w.x-a) = 0 <;> simp [erased,fullStep,h,eraseThree]

def Safe (b : ℕ) (g : H → Status) (a t : ℕ) :=
  t = 3 → ∀ j, ageAt b (g j) = a → badge (g j) ≠ 2

structure Tagged (b : ℕ) (g : H → Status) (w : Window) : Prop where
  fit : LegalFits b g (erased w)
  x : Safe b g 1 w.tx
  y : Safe b g 2 w.ty
  z : Safe b g 3 w.tz

theorem safe_new (f : Flow b u g r) :
    Safe (b+1) (later b g r) 1 (Refined.tag m r) := by
  intro e j recent
  have nr : ¬ has r 2 := by
    unfold Refined.tag at e
    split_ifs at e <;> first | assumption | contradiction
  obtain ⟨dark,dead⟩ := (f.recent j).mp recent
  simp only [later, afterwards, Status.after, if_neg dark, dead, Bool.false_eq_true,
    if_false, badge, premium]
  split
  · exact fun eq => nr ⟨j,eq⟩
  · decide

theorem safe_shift (f : Flow b u g r) {a t : ℕ} (lo : 0<a) (hi : a<3)
    (h : Safe b g a t) : Safe (b+1) (later b g r) (a+1) t := by
  intro e j date
  obtain ⟨prior,dark⟩ := (f.shift j a lo hi).mp date
  simp only [later, afterwards, Status.after, if_pos dark]
  exact h e j prior

theorem taggedNext (h : Tagged b g w) (f : Flow b u g r)
    (four : has r 4 ↔ m.Nonempty)
    (ready : History2754Arrival.domain (b+1) (later b g r))
    (marks : History2754Arrival.unique (later b g r)) :
    Tagged (b+1) (later b g r)
      (fullStep w (Fintype.card H) (engaged r).card (stays r) (Refined.tag m r)) := by
  refine ⟨?_,safe_new f,safe_shift f (by decide) (by decide) h.x,?_⟩
  · rw [erase_step,erase_tag]
    exact ⟨f.fullTransition four h.fit.toFullFits,ready,marks⟩
  · simp only [fullStep]
    split
    · intro e; contradiction
    · exact safe_shift f (by decide) (by decide) h.y


theorem Tagged.start (h : LegalFits b g w) : Tagged b g w := by
  have a := h.capX.1
  have c := h.capY.1
  have d := h.capZ.1
  have eq : erased w = w := by
    simp [erased,eraseThree,show w.tx ≠ 3 by omega,show w.ty ≠ 3 by omega,show w.tz ≠ 3 by omega]
  rw [←eq] at h
  exact ⟨h,fun e => by omega,fun e => by omega,fun e => by omega⟩

theorem Tagged.step (h : Tagged b g w) (x : Bits 4) (l : Labeling m H)
    (y : Choices g u b (stencil b x) (role l))
    (v : weight g u b (pickBand g (picked y)) ≠ 0) :
    Tagged (b+1) (later b g (picked y))
      (fullStep w (Fintype.card H) (w.k+load (pickBand g (picked y)) false+load (pickBand g (picked y)) true)
        (stays (picked y)) (Refined.tag m (picked y))) := by
  have f : Flow b u g (picked y) :=
    ⟨h.fit.reach,v,fun t => noIdle (y:=picked y t) (s:=g t) (u:=u) (f:=stencil b x)
      (l:=role l t) (List.get_mem ..),onlyFour y⟩
  have t := taggedNext h f (actualFour y) (History2754Arrival.next h.fit.ready y)
    (History2754Arrival.retainUnique (a:=l) h.fit.ready h.fit.marks y)
  rw [moveCount h.fit.reach f.idle,h.fit.k] at t
  exact t

#print axioms Tagged.start
#print axioms Tagged.step
#print axioms taggedNext
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
