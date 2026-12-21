import Uniform2754LateWeightedReady

/-! A run cannot be longer than the part of its block already traversed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


namespace Rank
theorem run_le {v : Node} {b d : ℕ} (h : v ∈ layer b d) : v.run ≤ d := by
  induction d generalizing v with
  | zero =>
    simp only [layer,List.mem_singleton] at h
    subst v
    exact le_rfl
  | succ d ih =>
    rw [layer] at h
    obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    have le := ih hz
    change u.run ≤ d+1
    unfold Node.next at hu
    rcases List.mem_append.mp hu with hu|hu
    · obtain ⟨m,_,hm⟩ := List.mem_flatMap.mp hu
      unfold Node.free at hm
      dsimp only at hm
      split at hm
      · simp at hm
        rcases hm with rfl|rfl|rfl|rfl <;> simp
      · simp at hm
        rcases hm with rfl|rfl|rfl <;> simp
    · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hu
      simp [Node.extend] at hk
      rcases hk with rfl|rfl <;> simp [le]

#print axioms run_le
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
