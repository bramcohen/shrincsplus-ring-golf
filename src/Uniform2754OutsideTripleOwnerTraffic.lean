import Uniform2754OutsideTripleOwnerAdjacent
import Uniform2754OutsideTripleOverlapTraffic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {n t b : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ}
variable (D : Traffic n)
open Schedule

/-- The weight can inspect rank data, terminal sites and the indicated visits.
A nonzero weight must actually realize those visits. -/
structure Supported (k : Fin 3) (r : Ticket) (W : Bucket n → ℚ) : Prop where
  nn : ∀ a, 0 ≤ W a
  seen : ∀ a, W a ≠ 0 → D.Live k r a
  stable : ∀ a i x y, (draw k x).2 = (draw k y).2 →
    (Event.path k x).site 44 = (Event.path k y).site 44 →
    (∀ j ∈ D.times i ∪ D.starts i, Bridge.Visit k j x y) →
    (∀ j ∈ D.centers i, (Event.path k x).site j = (Event.path k y).site j) → W (update a i x) = W (update a i y)

theorem routeLocal {L : List (Mark n)}
    (ok : ∀ m ∈ L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ t < m.u)
    (supported : D.Supported k r W) (hb : b≤1) (ht : t≤26)
    (i : Fin n) (away : t+1 ∉ D.times i ∧ t+1 ∉ D.starts i) :
    Repair.Local k t r (fun a => W a * cost k r L a) i (0,b) (D.toSchedule.fee t b i) := by
  let F := fun a => W a * cost k r L a
  have nn (a) : 0 ≤ F a := mul_nonneg (supported.nn a) (indNN _)
  by_cases hit : ∃ a, F a ≠ 0 ∧ At k t r (0,b) (a i)
  · obtain ⟨a,h,at0⟩ := hit
    obtain ⟨w,g⟩ := mul_ne_zero_iff.mp h
    obtain ⟨live,cen⟩ := D.clear (supported.seen a w) hb at0 away
    have lim (j) (hj : j ∈ D.times i ∪ D.starts i) : j<44 := by
      rcases mem_union.mp hj with u|u
      · exact D.limit i j u
      exact D.startsLt i j u
    have z : holds k r L a := by
      by_contra no
      simp [cost,Masks.ind,no] at g
    have sep (m) (hm : m ∈ L) (e : m.i = i) : t+8+b < m.u+m.c := by
      obtain ⟨y,_,after⟩ := ok m hm
      have p := z m hm
      rw [e] at p
      exact lt_of_not_ge fun bad => pairWide after bad hb y at0 p
    have same (d : Bucket n) (x y : Ticket) (fix : Owner.fixed k (t+10+b) x y)
        (visit : ∀ j ∈ D.times i ∪ D.starts i, Bridge.Visit k j x y)
        (site : ∀ j ∈ D.centers i, (Event.path k x).site j = (Event.path k y).site j) :
        F (update d i x) = F (update d i y) := by
      exact congrArg₂ (· * ·) (supported.stable d i x y fix.1
        (Owner.later fix 44 (by omega) le_rfl) visit site) (wideStable ok hb ht d i sep x y fix)
    obtain ⟨lo,hi⟩ := D.toSchedule.interval t i
    by_cases start : D.toSchedule.span t i ≤ t+1
    · let s := t+1-D.toSchedule.span t i
      have eq : t+1=s+D.toSchedule.span t i := by unfold s;omega
      refine Bridge.shortLocal hb lo hi eq (by omega) nn ?_
      intro d x y fix
      have e : s+(D.toSchedule.span t i+(9+b)) = t+10+b := by omega
      apply same
      · rw [←e]
        exact ⟨fix.1.2.1,fun l hl => fix.1.2.2 l (Or.inr hl),fix.2⟩
      · intro j hj
        exact Bridge.bridgeVisit fix (by omega) j (lim j hj) (by have := live j hj;omega)
      intro j hj
      rcases cen j hj with before|after
      · exact Bridge.earlier fix (by omega) j (by omega)
      exact Bridge.later fix j (by omega) (D.centersLe i j hj)
    have sp : D.toSchedule.span t i = 11 := by
      unfold span at start ⊢
      split_ifs at start ⊢ with h1 h2
      · have := (mem_filter.mp h1).2.1;omega
      · have := (mem_filter.mp h2).2.1;omega
      rfl
    have rate : D.toSchedule.fee t b i = 1/(511+512*(b:ℚ)) := by
      unfold Schedule.fee
      rw [sp]
      interval_cases b <;> norm_num
    rw [rate]
    refine freshLocal nn hb ht i ?_
    intro _ _ _ d x y fix
    apply same d x y fix
    · exact fun j hj => Bridge.ownerVisit fix j (lim j hj) (by have := live j hj;omega)
    exact fun j hj => Owner.later fix j (by have := cen j hj;omega) (D.centersLe i j hj)
  intro a
  have pos : 0 ≤ D.toSchedule.fee t b i := by
    obtain ⟨lo,hi⟩ := D.toSchedule.interval t i
    unfold Schedule.fee
    generalize D.toSchedule.span t i = u at *
    interval_cases u <;> interval_cases b <;> norm_num
  refine le_trans (b:=0) (sum_nonpos ?_) (mul_nonneg pos (sum_nonneg fun x _ => nn _))
  intro x _
  split
  · rename_i hx
    exact (Classical.byContradiction fun nz =>
      hit ⟨update a i x,nz,by simpa only [update_self] using hx⟩ : F (update a i x) = 0).le
  exact le_rfl


#print axioms routeLocal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
