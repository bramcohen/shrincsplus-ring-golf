import Uniform2754LatePrefixSample

/-! A refinement fixes the target turn, fixes the site and turn of
every observed lane, and fixes the parent sites of the new pair. -/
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


def Sample.cut (k : Fin 3) (t : ℕ) (H : Conditions n) (w : Sample n j) (i : Fin n) : Ticket → Prop :=
  if i ∈ touched k w.x w.y w.tr t then
    fun a => pin k t (H i) ((Event.path k (w.y i)).site t) a ∧ Event.turn a t = Event.turn (w.y i) t
  else if i ∈ waiting w.tr (t+1) then pin k (t+1) (H i) ((Event.path k (w.y i)).site (t+1))
  else H i

def Sample.targetCut (t : ℕ) (P : Ticket → Prop) (w : Sample n j) (a : Ticket) :=
  P a ∧ Event.turn a t = Event.turn w.x t

theorem cut_ready (hi : t < 46) (z : Stable k q t u μ p D) (w : Sample n j) (i : Fin n) :
    Exposed k (t+1) (w.cut k t u.H i) := by
  unfold Sample.cut
  split
  · exact ((pin_ready (z.lanes i) le_rfl hi.le _).later (Nat.le_succ t)).both (exposedDir k hi _)
  split
  · exact pin_ready (z.lanes i) (Nat.le_succ _) hi _
  · exact (z.lanes i).later (Nat.le_succ t)

theorem cut_off (off : i ∉ busy k w.x w.y w.tr t ∪ newUses w.tr t) :
    w.cut k t u.H i = u.H i := by
  simp only [mem_union,newUses,not_or] at off
  simp [Sample.cut,touched,off.1,off.2.1,off.2.2]

theorem cut_self (hw : w.hit q t u) (k : Fin 3) : history (w.cut k t u.H) w.y := by
  intro i
  have h := hw.2.2.1 i
  unfold Sample.cut
  split
  · exact ⟨⟨h,rfl⟩,rfl⟩
  split
  · exact ⟨h,rfl⟩
  · exact h

theorem cut_old {a : Ticket} (h : w.cut k t u.H i a) : u.H i a := by
  unfold Sample.cut at h
  split at h
  · exact h.1.1
  split at h
  · exact h.1
  · exact h

theorem cut_site {a : Ticket} (h : w.cut k t u.H i a)
    (mem : i ∈ touched k w.x w.y w.tr t ∨ i ∈ waiting w.tr (t+1)) :
    (Event.path k a).site (t+1) = (Event.path k (w.y i)).site (t+1) := by
  unfold Sample.cut at h
  split at h
  · have turn : (Event.path k a).dir t = (Event.path k (w.y i)).dir t := h.2
    rw [Path.follows,Path.follows,h.1.2,turn]
  · rename_i off
    rw [if_pos (mem.resolve_left off)] at h
    exact h.2

theorem cut_look {a : Ticket} (h : w.cut k t u.H i a)
    (mem : i ∈ touched k w.x w.y w.tr t) :
    (Event.path k a).site t = (Event.path k (w.y i)).site t ∧
      Event.turn a t = Event.turn (w.y i) t := by
  rw [Sample.cut,if_pos mem] at h
  exact ⟨h.1.2,h.2⟩

#print axioms cut_site
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
