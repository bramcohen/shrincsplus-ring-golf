import Uniform2754ImagesFeed
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
variable {V : Type} (r : V → V → Bool) (l u : List V)
theorem pull_step (s : ℕ) (v : V) (a : (s+1)/2 ≤ l.length) (b : s/2 ≤ u.length)
    (h : pull l u s = some v) :
    push (loaded l u s) s v = loaded l u (s+1) ∧
    (s+1+1)/2 ≤ l.length ∧ (s+1)/2 ≤ u.length := by
  unfold pull at h
  unfold push loaded
  split at h <;> rename_i z
  · obtain ⟨e,rfl⟩ := List.getElem?_eq_some_iff.mp h
    rw [if_pos z,show (s+1)/2 = s/2 by omega,show (s+1+1)/2 = s/2+1 by omega,
      List.take_succ_eq_append_getElem e]
    exact ⟨rfl,by omega,by omega⟩
  · obtain ⟨e,rfl⟩ := List.getElem?_eq_some_iff.mp h
    rw [if_neg z,show (s+1+1)/2 = (s+1)/2 by omega,show (s+1)/2 = s/2+1 by omega,
      List.take_succ_eq_append_getElem e]
    exact ⟨rfl,by omega,by omega⟩

theorem feedBack (k s t n : ℕ) (z : ℕ × List (V × V))
    (a : (s+1)/2 ≤ l.length) (b : s/2 ≤ u.length)
    (m : n+s = l.length+u.length) (le : n ≤ k)
    (e : feed r (pull l u) k s t (loaded l u s) = some z) :
    z = readPairs r l u n s t := by
  induction k generalizing s t n z with
  | zero =>
    have : n = 0 := by omega
    subst n; cases e; rfl
  | succ k ih =>
    rw [feed] at e
    split at e
    · rename_i q
      cases e; cases n <;> simp [readPairs,q]
    · rename_i q
      cases h : pull l u s with
      | none => simp [h] at e
      | some v =>
        obtain ⟨d,g,j⟩ := pull_step l u s v a b h
        cases n with
        | zero => omega
        | succ n =>
          have p : newp r (loaded l u (s+1)).left (loaded l u (s+1)).right s = newp r l u s :=
            prefixStep _ _ _ _ _ _ le_rfl le_rfl
          cases f : feed r (pull l u) k (s+1) (t-(newp r l u s).length) (loaded l u (s+1)) with
          | none => simp [h,d,p,f] at e
          | some w =>
            have y := ih _ _ n w g j (by omega) (by omega) f
            simp [h,d,p,f] at e
            subst z
            rw [readPairs,if_neg q,y]
#print axioms feedBack
end Uniform2754.Calls.Stream
