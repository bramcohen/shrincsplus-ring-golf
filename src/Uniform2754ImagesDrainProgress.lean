import Uniform2754ImagesDrain
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
variable {V : Type} (r : V → V → Bool) (get : ℕ → Option V)

theorem progress (k s t : ℕ) (b : Buffer V) (a : List (V × V))
    (z : List (V × V) × Cursor V) (e : drain r get k s t b a = some z) :
    s ≤ z.2.position ∧ z.2.position + z.2.fuel = s+k ∧
      ∀ i, s ≤ i → i < z.2.position → (get i).isSome := by
  induction k generalizing s t b a z with
  | zero =>
    rw [drain] at e
    split at e <;> cases e <;> simp <;> omega
  | succ k ih =>
    rw [drain] at e
    split at e
    · cases e
      simp
      omega
    · cases c : get s with
      | none => simp [c] at e
      | some x =>
        let f := push b s x
        let m := newp r f.left f.right s
        simp only [c,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at e
        cases d : drain r get k (s+1) (t-a.length) f m with
        | none =>
          unfold m f at d
          rw [d] at e
          contradiction
        | some w =>
          obtain ⟨h,q,l⟩ := ih _ _ _ _ _ d
          unfold m f at d
          rw [d,Option.bind_some] at e
          cases e
          dsimp only
          refine ⟨by omega,by omega,?_⟩
          intro i lo hi
          by_cases j : i = s
          · simp [j,c]
          · exact l i (by omega) hi
#print axioms progress
end Uniform2754.Calls.Stream
