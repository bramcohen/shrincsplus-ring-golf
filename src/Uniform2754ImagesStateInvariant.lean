import Uniform2754ImagesStateCost
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
variable {V S : Type} (r : V → V → Bool) (next : S → Option (V × S))
def preserves (I : S → Prop) := ∀ s v t, I s → next s = some (v,t) → I t

theorem driveInv {I : S → Prop} (h : preserves next I)
    (k s t : ℕ) (b : Buffer V) (a : List (V × V)) (u : S) (z : Reply V) (y : S)
    (e : I u) (q : drive r next k s t b a u = some (z,y)) :
    I y ∧ z.2.position + z.2.fuel = s+k := by
  induction k generalizing s t b a u z y with
  | zero =>
    rw [drive] at q
    split at q <;> cases q <;> exact ⟨e,rfl⟩
  | succ k ih =>
    rw [drive] at q
    split at q
    · cases q; exact ⟨e,rfl⟩
    · cases g : next u with
      | none => simp [g] at q
      | some w =>
        obtain ⟨v,d⟩ := w
        let c := push b s v
        cases f : drive r next k (s+1) (t-a.length) c (newp r c.left c.right s) d with
        | none => simp [g,← show c = push b s v from rfl,f] at q
        | some w =>
          obtain ⟨l,j⟩ := w
          have p := ih _ _ _ _ _ _ _ (h _ _ _ e g) f
          simp [g,← show c = push b s v from rfl,f,Option.some.injEq,
            Prod.mk.injEq] at q
          obtain ⟨rfl,rfl⟩ := q
          exact ⟨p.1,p.2.trans (by omega)⟩
#print axioms driveInv
end Uniform2754.Calls.Stream
