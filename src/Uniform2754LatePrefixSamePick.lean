import Uniform2754LatePrefixPinPrice

/-! Completions selecting the same physical choice are covered by
one representative. Active lanes are specified by the survivor set,
the others by the ordered service bits and the selected sites. -/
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
  (eq : v.pick k t = w.pick k t)

theorem pick_target (eq : v.pick k t = w.pick k t) : Event.turn v.x t = Event.turn w.x t := by
  rw [←(actual_draw v.x v.y v.tr t).1,←(actual_draw w.x w.y w.tr t).1]
  exact congrArg (fun a => a.draw.c) eq

theorem pick_action (eq : v.pick k t = w.pick k t) : atTime v.tr t = atTime w.tr t := by
  have plan : selection k v.x v.y v.tr t = selection k w.x w.y w.tr t := congrArg Choice.plan eq
  rw [←selected_action k v.x v.y,←selected_action k w.x w.y,plan,pick_target eq]

include z hw hv eq

theorem pick_busy (m : i ∈ busy k w.x w.y w.tr t) : Event.turn (v.y i) t = Event.turn (w.y i) t := by
  rcases mem_union.mp m with a|d
  · have keep : survivors k v.x v.y v.tr t = survivors k w.x w.y w.tr t :=
      congrArg Choice.keep eq
    have iff := Finset.ext_iff.mp keep i
    simp only [survivors,mem_filter,←(z.same _ _ hw hv).center,a,true_and,pick_target eq] at iff
    have aux (a b c : Bool) : (a = c ↔ b = c) → a = b := by revert a b c; decide
    exact aux _ _ _ iff
  · obtain ⟨l,b,dueEq,rfl⟩ := due_wait.mp d
    have bits : drawAt v.x v.y v.tr t = drawAt w.x w.y w.tr t := congrArg Choice.draw eq
    have prev := (z.localFacts w hw).fixed.last _ hv.2.1
    simp only [drawAt,←hits_due hw hv,dueEq,prev] at bits
    have choices : b = previous w.x t ∨ b = !(previous w.x t) := by
      cases b <;> cases previous w.x t <;> decide
    rcases choices with rfl|rfl
    · exact congrArg Draw.d bits
    · exact congrArg Draw.e bits

theorem pick_direct (h : Legal k v.x v.y v.tr) (g : Legal k w.x w.y w.tr)
    (m : i ∈ singles w.tr t) :
    (Event.path k (v.y i)).site t = (Event.path k (w.y i)).site t ∧
    Event.turn (v.y i) t = Event.turn (w.y i) t := by
  obtain ⟨b,e⟩ := singles_iff.mp m
  have act := (pick_action eq).trans e
  have plan : selection k v.x v.y v.tr t = selection k w.x w.y w.tr t := congrArg Choice.plan eq
  simp only [selection,act,e,Plan.direct.injEq] at plan
  have same := (z.localFacts w hw).fixed.target _ hv.2.1
  have bit : (Event.path k v.x).dir t = (Event.path k w.x).dir t := pick_target eq
  have far : decide (¬central k v.x v.y i t) = decide (¬central k w.x w.y i t) := plan.2.2.2
  rw [(actual_service h act).1,(actual_service g e).1,(actual_service h act).2.1,
    (actual_service g e).2.1,far,pick_target eq,directSite,directSite,bit,same]
  exact ⟨rfl,rfl⟩

theorem pick_pending (h : Legal k v.x v.y v.tr) (g : Legal k w.x w.y w.tr)
    (m : i ∈ waiting w.tr (t+1)) :
    (Event.path k (v.y i)).site (t+1) = (Event.path k (w.y i)).site (t+1) := by
  obtain ⟨l,b,e,rfl⟩ := waiting_iff.mp m
  have same := (z.localFacts w hw).fixed.target _ hv.2.1
  have bit : (Event.path k v.x).dir t = (Event.path k w.x).dir t := pick_target eq
  rw [exact_pair_site h ((pick_action eq).trans e),exact_pair_site g e]
  unfold pairSite Sibling
  rw [same,bit]

#print axioms pick_direct
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
