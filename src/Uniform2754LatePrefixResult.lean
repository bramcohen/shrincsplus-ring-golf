import Uniform2754LatePrefixCoherent

/-! The positive completions of a refinement select the same
survivor set, pending bits and plan as the representative. -/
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

variable (z : Stable k q t u μ p D) (hw : w.hit q t u) (hv : v.hit q t u)
  (e : Refines k t u w v)

include z hw hv e

theorem Refines.keep_eq :
    survivors k v.x v.y v.tr t = survivors k w.x w.y w.tr t := by
  rw [survivors,survivors,←(z.same _ _ hw hv).center,e.target.2]
  apply filter_congr
  intro i m
  have hit : i ∈ touched k w.x w.y w.tr t := mem_union_left _ (mem_union_left _ m)
  rw [(cut_look (e.lanes i) hit).2]

theorem Refines.draw_eq : drawAt v.x v.y v.tr t = drawAt w.x w.y w.tr t := by
  have last := (z.localFacts w hw).fixed.last _ hv.2.1
  unfold drawAt
  rw [←hits_due hw hv,last,e.target.2]
  cases eq : due w.tr t with
  | none => rfl
  | some l =>
    have bit (b : Bool) : Event.turn (v.y (l b)) t = Event.turn (w.y (l b)) t := by
      have m : l b ∈ waiting w.tr t := due_wait.mpr ⟨l,b,eq,rfl⟩
      exact (cut_look (e.lanes _) (mem_union_left _ (mem_union_right _ m))).2
    simp only [bit]

theorem Refines.plan_eq :
    selection k v.x v.y v.tr t = selection k w.x w.y w.tr t := by
  have same := z.same _ _ hw hv
  have eq : freshAt k v.x v.y v.tr t = freshAt k w.x w.y w.tr t := by
    funext i
    apply Bool.eq_iff_iff.mpr
    unfold freshAt
    rw [decide_eq_true_eq,decide_eq_true_eq,counted,counted,same.dates,same.busy_eq hw hv]
  simp only [selection,e.action,eq,e.target.2]
  cases a : atTime w.tr t with
  | none => rfl
  | some act =>
    cases act with
    | inr l => rfl
    | inl uv =>
      obtain ⟨i,b⟩ := uv
      have m : i ∈ touched k w.x w.y w.tr t := mem_union_right _ (singles_iff.mpr ⟨b,a⟩)
      have site := (cut_look (e.lanes i) m).1
      have target := (z.localFacts w hw).fixed.target _ hv.2.1
      have iff : central k v.x v.y i t ↔ central k w.x w.y i t := by
        unfold central; rw [site,target]
      simp only [iff]

theorem Refines.pick_eq : v.pick k t = w.pick k t := by
  simp only [Sample.pick,picked,e.keep_eq z hw hv,e.draw_eq z hw hv,e.plan_eq z hw hv]

theorem Refines.waived_eq (b : Bool) :
    waived k v.x v.y v.tr t b = waived k w.x w.y w.tr t b := by
  rw [waived,waived,←hits_due hw hv,e.plan_eq z hw hv,(z.localFacts w hw).fixed.last _ hv.2.1]

theorem Refines.move_eq (h : Legal k v.x v.y v.tr) (g : Legal k w.x w.y w.tr) (le : t ≤ j) :
    physicalMove k v.x v.y v.tr t = physicalMove k w.x w.y w.tr t := by
  have eq (b : Sample n j) (hb : b.hit q t u) (ok : Legal k b.x b.y b.tr) :
      (b.pick k t).move (rowFor k n j) t (u.state.reset (rowFor k n j) t) (previous b.x t) =
        physicalMove k b.x b.y b.tr t := by
    have c := (z.localFacts b hb).core
    have center : (u.state.reset (rowFor k n j) t).center = (active k b.x b.y b.tr t).card := by
      unfold State.reset; split <;> exact c.center
    exact picked_move ok le center (state_pending ok c.counts.reset center)
  rw [←eq v hv h,←eq w hw g,e.pick_eq z hw hv,(z.localFacts w hw).fixed.last _ hv.2.1]

theorem Refines.helpers_eq (g : Legal k w.x w.y w.tr) (h : Legal k v.x v.y v.tr) :
    (calendar k v.x v.y v.tr).helpers t = (calendar k w.x w.y w.tr).helpers t := by
  have center := (z.same _ _ hw hv).center
  have test : groupTest k v.x v.y v.tr t ↔ groupTest k w.x w.y w.tr t := by
    have mode : modeOf v.x v.y v.tr t = modeOf w.x w.y w.tr t := by
      rw [←(actual_draw v.x v.y v.tr t).2.2,←(actual_draw w.x w.y w.tr t).2.2,
        e.draw_eq z hw hv,(z.localFacts w hw).fixed.last _ hv.2.1,
        ←due_queued,←due_queued,←hits_due hw hv]
    simp only [groupTest,e.action,←survivors_card,e.keep_eq z hw hv,←center,
      (mode_spec h t).2.1,(mode_spec g t).2.1,mode,←due_queued,←hits_due hw hv]
  have send : sends v.tr t = sends w.tr t := by funext i; unfold sends; rw [e.action]
  simp only [calendar,test,←center,send]

#print axioms Refines.helpers_eq
#print axioms Refines.move_eq
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
