import Uniform2754CarrierSlotSortedPoly

/-! Four sorted marks and at most three extra ticket marks fit the
three-bit fields used in the packed comparisons. -/
namespace Uniform2754.CarrierSlot
set_option maxHeartbeats 1600000
variable {u : Rule}

theorem choice_marks {r : Rate} {m : ℕ} {p : Part} (h : p ∈ choices r m) : p.marks = m := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact Nat.add_sub_of_le (Nat.le_of_lt_succ (List.mem_range.mp hy))

theorem packet_marks (b l g : ℕ) (x : Tail) (h : x ∈ packets u b l g) :
    marks x.parts ≤ l := by
  induction l generalizing x g with
  | zero =>
    simp [packets] at h
    simp [h,marks]
  | succ l ih =>
    rw [packets] at h
    split at h
    · simp only [List.mem_singleton] at h
      simp [h,marks]
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
    split at hk
    · contradiction
    obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hk
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    change p.marks + marks y.parts ≤ _
    rw [choice_marks hp,Nat.add_comm]
    exact Nat.succ_le_succ (ih _ _ hy)

theorem sorted_marks (ok : Bounded u) (fuel j r g : ℕ) (x : Entry)
    (h : x ∈ sorted u fuel j r g) : marks x.parts ≤ r+3 := by
  induction fuel generalizing x j r g with
  | zero => simp [sorted] at h
  | succ fuel ih =>
    rw [sorted] at h
    split at h
    · cases e : u.stop j r g with
      | some l =>
        rw [e] at h
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        exact (packet_marks _ _ _ _ hy).trans ((ok.stop _ _ _ _ e).trans (Nat.le_add_left _ _))
      | none =>
        rw [e] at h
        obtain ⟨m,hm,h'⟩ := List.mem_flatMap.mp h
        have := List.mem_range.mp hm
        split at h'
        · obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp h'
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
          change p.marks + marks y.parts ≤ _
          rw [choice_marks hp]
          have := ih _ _ _ _ hy
          omega
        contradiction
    contradiction

def Small (i : Index) := i.1 < 8 ∧ i.2.1 < 8 ∧ i.2.2 < 8

theorem menu_small (ok : Bounded u) (g : ℕ) (x : Entry) (h : x ∈ menu u 4 g) :
    Small (counts x) := by
  have m : marks x.parts < 8 := by
    rcases List.mem_append.mp h with a|a
    · unfold direct at a
      split at a
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp a
        change p.marks + 0 < 8
        rw [choice_marks hp]
        decide
      contradiction
    exact Nat.lt_succ_of_le (sorted_marks ok _ _ _ _ _ a)
  exact ⟨m,lt_of_le_of_lt (early_le _) m,lt_of_le_of_lt (returns_le _) m⟩

#print axioms menu_small
end Uniform2754.CarrierSlot
