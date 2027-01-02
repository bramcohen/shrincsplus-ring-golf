import HeavyLossDual2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


/-- Only these count invariants are needed for the rational growth bound. -/
structure Counts (r : Row) (s : State) : Prop where
  busy : s.busy ≤ s.count
  count : s.count ≤ r.lanes
  active : s.marks.active.length ≤ s.center

variable {r : Row} {s : State}

theorem Counts.reset (h : Counts r s) (t : ℕ) : Counts r (s.reset r t) := by
  unfold State.reset
  split
  · exact ⟨le_rfl,h.busy.trans h.count,h.active⟩
  · exact h

theorem split_length {l : List ℕ} {m : Marks} (h : m ∈ splitMarks l) :
    m.active.length ≤ l.length := by
  induction l generalizing m with
  | nil =>
    simp [splitMarks] at h
    subst m
    exact le_rfl
  | cons x xs ih =>
    rw [splitMarks,List.mem_flatMap] at h
    obtain ⟨a,ha,h⟩ := h
    have e := ih ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> simp only [List.length_cons] <;> omega

theorem one_slot (h : Counts r s) (a : Bool) (ha : s.slots r a ≠ 0) :
    s.busy + 1 ≤ s.count + a.toNat ∧ s.count + a.toNat ≤ r.lanes := by
  have hb := h.busy
  have hn := h.count
  cases a <;> simp [State.slots] at ha ⊢ <;> omega

theorem two_slots (h : Counts r s) (a c : Bool) (ha : s.slots r a ≠ 0)
    (hc : 0 < s.slots r c - (a == c).toNat) :
    s.busy + 2 ≤ s.count + (a.toNat + c.toNat) ∧
    s.count + (a.toNat + c.toNat) ≤ r.lanes := by
  have hb := h.busy
  have hn := h.count
  cases a <;> cases c <;> simp [State.slots] at ha hc ⊢ <;> omega

structure FitsMove (r : Row) (s : State) (i : ℕ) (v : Move) : Prop where
  busy : v.center + 2*v.pending.toNat ≤ s.count + v.added
  cap : s.count + v.added ≤ r.lanes
  marks : i + (if v.check = .join then 1 else 0) ≤ v.center
  old : v.check = .old → s.center ≤ v.center

theorem fits_activate (h : Counts r s) (t i next w : ℕ) (a : Bool)
    (lower : i ≤ next) (upper : next ≤ s.busy) {v : Move}
    (mem : v ∈ activate r t s i next w a) : FitsMove r s i v := by
  unfold activate at mem
  dsimp only at mem
  split at mem
  · simp at mem
  rename_i nz
  rcases List.mem_append.mp mem with direct|pair
  · have slot := one_slot h a nz
    split at direct
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at direct
      rcases direct with rfl|rfl|rfl <;> constructor <;> simp <;> omega
    · simp at direct
  · split at pair
    · obtain ⟨c,_,p⟩ := List.mem_flatMap.mp pair
      try dsimp only at p
      split at p
      · rename_i test
        have rest : 0 < s.slots r c - (a == c).toNat := by
          simp only [Bool.and_eq_true,decide_eq_true_eq] at test
          exact test.2
        have slot := two_slots h a c nz rest
        obtain rfl := List.mem_singleton.mp p
        constructor <;> simp <;> omega
      · simp at p
    · simp at pair

#print axioms Counts.reset
#print axioms split_length
#print axioms one_slot
#print axioms two_slots
#print axioms fits_activate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
