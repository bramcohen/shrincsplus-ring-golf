import Uniform2754TransportChains
import Uniform2754TransportQueueSiteSearch
namespace Uniform2754.Menu.Transport.QueueSite.Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
namespace Chains
variable (t : Chains) (stop : State → Bool)

theorem contains (n : ℕ) (s : State) :
    s.history ⊆ (t.walk stop n s).history := by
  induction n generalizing s with
  | zero => exact List.Subset.refl _
  | succ n ih =>
    rw [walk]
    split
    · exact List.Subset.refl _
    split
    · exact List.Subset.refl _
    · rename_i r e
      have h : s.history ⊆ (s.apply r).history := by
        cases r <;> exact fun _ h => List.mem_append_left _ h
      dsimp only
      split
      · exact List.Subset.trans h (ih _)
      · exact h

theorem replay (u : Chains) (other : State → Bool) (final : State)
    (early : ∀ s : State, s.Valid → s.history ⊆ final.history → stop s = other s)
    (ok : ∀ s : State, s.Valid → s.history ⊆ final.history → t.Clean s ∧ u.Clean s)
    (n : ℕ) (s : State) (v : s.Valid) (e : t.walk stop n s = final) :
    u.walk other n s = final := by
  induction n generalizing s with
  | zero => exact e
  | succ n ih =>
    have old := t.contains stop (n+1) s
    rw [e] at old
    rw [walk,early s v old] at e
    rw [walk]
    split at e
    · rename_i hs
      rw [if_pos hs]
      exact e
    · rename_i hs
      rw [if_neg hs]
      cases hn : s.next with
      | none => simpa only [hn] using e
      | some r =>
        simp only [hn] at e
        have vr := s.next_valid v hn
        have sub : (s.apply r).history ⊆ final.history := by
          rw [←e]
          split
          · exact t.contains stop n _
          · exact List.Subset.refl _
        obtain ⟨a,b⟩ := ok _ vr sub
        rw [if_pos a] at e
        simp only [if_pos b]
        exact ih _ vr e

theorem scans {A : Type} (t : Chain A) (xs : List A) (nd : xs.Nodup)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, t.atDegree 0 i = t.atDegree 0 j → i = j) :
    t.scan [] xs = true := by
  apply (t.scan_iff xs [] (by simp)).mpr
  simpa using nd.map_on inj

end Chains
end
end Uniform2754.Menu.Transport.QueueSite.Search
