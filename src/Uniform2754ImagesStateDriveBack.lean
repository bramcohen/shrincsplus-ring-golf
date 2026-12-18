import Uniform2754ImagesStateTrack
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
variable {V S : Type} (r : V → V → Bool) (next : S → Option (V × S))
theorem driveBack (get : ℕ → Option V) (n : ℕ) (P : Tracks next get n)
    (k s t : ℕ) (b : Buffer V) (a : List (V × V)) (u : S) (z : Reply V) (y : S)
    (h : P.atIndex u s) (le : s+k ≤ n) (q : drive r next k s t b a u = some (z,y)) :
    drain r get k s t b a = some z ∧ P.atIndex y z.2.position := by
  induction k generalizing s t b a u z y with
  | zero =>
    rw [drive] at q
    rw [drain]
    split at q <;> rename_i e <;> cases q <;> simp [e,h]
  | succ k ih =>
    rw [drive] at q
    rw [drain]
    split at q
    · rename_i e
      cases q
      exact ⟨by rw [if_pos e],h⟩
    · rename_i e
      rw [if_neg e]
      cases g : next u with
      | none => simp [g] at q
      | some w =>
        obtain ⟨v,d⟩ := w
        obtain ⟨l,p⟩ := P.step _ _ _ _ h (by omega) g
        let c := push b s v
        let m := newp r c.left c.right s
        cases j : drive r next k (s+1) (t-a.length) c m d with
        | none => unfold m c at j; simp [g,j] at q
        | some w =>
          obtain ⟨o,i⟩ := w
          obtain ⟨f,b'⟩ := ih _ _ _ _ _ _ _ p (by omega) j
          unfold m c at j f
          simp only [g,Option.bind_eq_bind,Option.bind_some,Option.pure_def,j] at q
          cases q
          exact ⟨by simp [l,f,prepend],b'⟩
#print axioms driveBack
end Uniform2754.Calls.Stream
