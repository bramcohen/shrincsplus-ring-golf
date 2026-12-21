import Uniform2754LateWeightedStep

/-! Bounds on both counters in the backward recurrence. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


variable {s : State} {r : Row} {t i n b : ℕ} {a : Bool} {w : Move}

structure Room (r : Row) (s : State) : Prop where
  enough : s.busy ≤ s.count
  limit : s.count ≤ r.lanes

def Fit (r : Row) (s : State) (w : Move) :=
  w.center + 2*w.pending.toNat ≤ s.count + w.added ∧ s.count + w.added ≤ r.lanes

theorem Room.reset (h : Room r s) (t : ℕ) : Room r (s.reset r t) := by
  unfold State.reset
  split
  · exact ⟨le_rfl,h.enough.trans h.limit⟩
  · exact h

theorem Room.activate_fit (h : Room r s) (le : n ≤ s.busy)
    (mem : w ∈ activate r t s i n b a) : Fit r s w := by
  have lo := h.enough
  have hi := h.limit
  unfold activate at mem
  dsimp only at mem
  generalize (if t < r.start then t else t-r.start) = age at mem
  split at mem
  · contradiction
  next size =>
    rcases List.mem_append.mp mem with mem|mem
    · split at mem
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl|rfl <;> cases a <;>
          simp [Fit,State.slots] at size ⊢ <;> omega
      · contradiction
    · split at mem
      · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp mem
        split at hc
        next rest =>
          rw [List.mem_singleton] at hc
          subst w
          have left := (Bool.and_eq_true _ _ |>.mp rest).2
          cases a <;> cases c <;> simp [Fit,State.slots] at size left ⊢ <;> omega
        · contradiction
      · contradiction

theorem Reach.fit (g : Reach r t s w) (h : Room r s) : Fit r s w := by
  obtain ⟨i,le,_,mode,hm,hw⟩ := g
  have hn : i+(mode == 2).toNat ≤ s.busy := by
    by_cases md : mode = 2
    · subst mode
      cases e : s.pending <;> simp [modes,State.busy,e] at hm ⊢
      omega
    · rw [beq_eq_false_iff_ne.mpr md]
      simp [State.busy]
      omega
  have lo := hn.trans h.enough
  have hi := h.limit
  unfold moves at hw
  dsimp only at hw
  split at hw
  · split at hw
    · rw [List.mem_singleton] at hw
      subst w
      simp [Fit,lo,hi]
    · contradiction
  · rcases List.mem_append.mp hw with hw|hw
    · split at hw
      · rw [List.mem_singleton] at hw
        subst w
        simp [Fit,lo,hi]
      · contradiction
    · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hw
      exact h.activate_fit hn ha

theorem Reach.room (g : Reach r t s w) (h : Room r s) (m : Marks) :
    Room r (target r t s m w) := ⟨(g.fit h).1,(g.fit h).2⟩

#print axioms Reach.room
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
