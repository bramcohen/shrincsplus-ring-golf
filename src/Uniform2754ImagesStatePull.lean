import Uniform2754ImagesDrainCursor
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
variable {V S : Type}
structure Provides (next : S → Option (V × S)) (get : ℕ → Option V) where
  atIndex : S → ℕ → Prop
  step : ∀ s i v, atIndex s i → get i = some v →
    ∃ t, next s = some (v,t) ∧ atIndex t (i+1)

variable (r : V → V → Bool) (next : S → Option (V × S))
def drive : ℕ → ℕ → ℕ → Buffer V → List (V × V) → S → Option (Reply V × S)
  | k,s,t,b,a,u => if t ≤ a.length then
      some ((a.take t,⟨k,s,b,a.drop t⟩),u)
    else match k with
      | 0 => some ((a,⟨0,s,b,[]⟩),u)
      | k+1 => do
        let (x,y) ← next u
        let c := push b s x
        let z ← drive k (s+1) (t-a.length) c (newp r c.left c.right s) y
        return (prepend a z.1,z.2)

theorem drive_ok (get : ℕ → Option V) (P : Provides next get)
    (k s t : ℕ) (b : Buffer V) (a : List (V × V)) (u : S) (z : Reply V)
    (h : P.atIndex u s) (q : drain r get k s t b a = some z) :
    ∃ y, drive r next k s t b a u = some (z,y) ∧ P.atIndex y z.2.position := by
  induction k generalizing s t b a u z with
  | zero =>
    rw [drain] at q
    rw [drive]
    split at q <;> rename_i e <;> cases q <;> simp [e,h]
  | succ k ih =>
    rw [drain] at q
    rw [drive]
    split at q
    · rename_i e
      cases q
      exact ⟨u,by rw [if_pos e],h⟩
    · rename_i e
      rw [if_neg e]
      cases g : get s with
      | none => simp [g] at q
      | some v =>
        obtain ⟨y,l,d⟩ := P.step u s v h g
        let c := push b s v
        let m := newp r c.left c.right s
        cases j : drain r get k (s+1) (t-a.length) c m with
        | none => unfold m c at j; simp [g,j] at q
        | some w =>
          obtain ⟨y',i,b'⟩ := ih _ _ _ _ _ _ d j
          unfold m c at j i
          simp only [g,Option.bind_eq_bind,Option.bind_some,Option.pure_def,j] at q
          cases q
          exact ⟨y',by simp [l,i,prepend],b'⟩
#print axioms drive_ok
end Uniform2754.Calls.Stream
