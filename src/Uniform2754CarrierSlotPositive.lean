import Uniform2754CarrierSlotPaths

namespace Uniform2754.CarrierSlot
noncomputable section
set_option maxHeartbeats 1600000

def Rule.valid (u : Rule) := ∀ k, 0 ≤ (u.rate k).used ∧ 0 ≤ (u.rate k).plain
variable {u : Rule} {p : Part} {k m : ℕ}

theorem choice_nn (ok : u.valid) (mem : p ∈ choices (u.rate k) m) : 0 ≤ p.price := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨a,b⟩ := ok k
  simp only [Part.price]
  positivity

theorem packet_nn (ok : u.valid) (b l g : ℕ) (y : Tail) (mem : y ∈ packets u b l g) :
    0 ≤ y.ticket ∧ 0 ≤ price y.parts := by
  induction l generalizing y g with
  | zero =>
    simp [packets] at mem
    simp [mem,price]
  | succ l ih =>
    rw [packets] at mem
    split at mem
    · simp only [List.mem_singleton] at mem
      simp [mem,price]
    obtain ⟨k,_,h⟩ := List.mem_flatMap.mp mem
    split at h
    · contradiction
    obtain ⟨p,hp,e⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp e
    obtain ⟨a,c⟩ := ih _ _ hx
    exact ⟨mul_nonneg (le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) a,
      mul_nonneg (choice_nn ok hp) c⟩

theorem sorted_nn (ok : u.valid) (fuel j r g : ℕ) (y : Entry) (mem : y ∈ sorted u fuel j r g) :
    0 ≤ y.ticket ∧ 0 ≤ price y.parts := by
  induction fuel generalizing j r g y with
  | zero => simp [sorted] at mem
  | succ fuel ih =>
    rw [sorted] at mem
    split at mem
    · split at mem
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
        exact packet_nn ok _ _ _ _ hx
      obtain ⟨m,_,h⟩ := List.mem_flatMap.mp mem
      split at h
      · obtain ⟨p,hp,e⟩ := List.mem_flatMap.mp h
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp e
        obtain ⟨a,c⟩ := ih _ _ _ _ hx
        exact ⟨a,mul_nonneg (choice_nn ok hp) c⟩
      contradiction
    contradiction

theorem menu_nn (ok : u.valid) (r g : ℕ) (x : Entry) (mem : x ∈ menu u r g) :
    0 ≤ x.price := by
  rcases List.mem_append.mp mem with h|h
  · unfold direct at h
    split at h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      simpa [Entry.price,price] using choice_nn ok hp
    contradiction
  obtain ⟨a,c⟩ := sorted_nn ok _ _ _ _ _ h
  exact mul_nonneg a c

#print axioms menu_nn
end
end Uniform2754.CarrierSlot
