import Uniform2754LatePrefixCut

/-! A refined box is specified by one representative completion.
Every completion in the box has the same new sites on the observed lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

structure Refines (k : Fin 3) (t : ℕ) (u : Frame n j) (w v : Sample n j) : Prop where
  target : w.targetCut t u.P v.x
  lanes : history (w.cut k t u.H) v.y
  trace : agrees (t+1) w.tr v.tr

theorem refines_self (hw : w.hit q t u) (k : Fin 3) : Refines k t u w w :=
  ⟨⟨hw.2.1,rfl⟩,cut_self hw k,fun _ _ => rfl⟩

theorem Refines.old (e : Refines k t u w v) (hw : w.hit q t u) (pos : 0 < q v.tr v.x v.y) :
    v.hit q t u :=
  ⟨pos,e.target.1,fun i => cut_old (e.lanes i),
    fun i lt => (hw.2.2.2 i lt).trans (e.trace i (Nat.lt_succ_of_lt lt))⟩

theorem Refines.action (e : Refines k t u w v) : atTime v.tr t = atTime w.tr t := by
  unfold atTime
  split
  · exact (e.trace _ (Nat.lt_succ_self _)).symm
  · rfl

theorem Refines.touch (e : Refines k t u w v) (hw : w.hit q t u)
    (hv : v.hit q t u) (same : Same k t w v) :
    touched k v.x v.y v.tr t = touched k w.x w.y w.tr t := by
  have eq : singles v.tr t = singles w.tr t := by ext i; simp only [singles_iff,e.action]
  rw [touched,touched,eq,same.busy_eq hw hv]

theorem Refines.new_wait (e : Refines k t u w v) :
    waiting v.tr (t+1) = waiting w.tr (t+1) := by
  ext i
  simp only [waiting_iff,e.action]

theorem target_step (z : FixedSites k t u w) {a : Ticket} (h : w.targetCut t u.P a) :
    (Event.path k a).site (t+1) = (Event.path k w.x).site (t+1) := by
  have bit : (Event.path k a).dir t = (Event.path k w.x).dir t := h.2
  rw [Path.follows,Path.follows,z.target a h.1,bit]

theorem Refines.same (e : Refines k t u w v) (hw : w.hit q t u)
    (hv : v.hit q t u) (z : Stable k q t u μ p D) : Same k (t+1) w v := by
  have old := z.same _ _ hw hv
  have touch := e.touch hw hv old
  constructor
  · ext i
    rw [active_next,active_next,touch]
    apply and_congr_right
    intro m
    unfold central
    rw [cut_site (e.lanes i) (.inl m),target_step (z.localFacts w hw).fixed e.target]
  · rw [observed_next,observed_next,touch,old.dates]

theorem Refines.fixed (e : Refines k t u w v) (hw : w.hit q t u)
    (hv : v.hit q t u) (z : Stable k q t u μ p D) (child : Frame n j)
    (P : child.P = w.targetCut t u.P) (H : child.H = w.cut k t u.H) :
    FixedSites k (t+1) child v := by
  have old := (z.localFacts w hw).fixed
  constructor
  · intro a ha
    rw [P] at ha
    exact (target_step old ha).trans (target_step old e.target).symm
  · intro a ha
    rw [P] at ha
    exact ha.2.trans e.target.2.symm
  · intro i hit a ha
    rw [H] at ha
    rw [busy,(e.same hw hv z).center.symm,e.new_wait] at hit
    have m := (mem_union.mp hit).imp_left fun u => (active_next.mp u).1
    exact (cut_site ha m).trans (cut_site (e.lanes i) m).symm

#print axioms Refines.fixed
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
