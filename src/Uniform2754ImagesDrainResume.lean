import Uniform2754ImagesDrainSplit
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
variable {V : Type} (r : V → V → Bool) (get : ℕ → Option V)

def finishMore (u : ℕ) (z : Reply V) :=
  (resumeCursor r get z.2 u).map (prepend z.1)

theorem drainMore (k s t u : ℕ) (b : Buffer V) (a : List (V × V)) :
    drain r get k s (t+u) b a = (drain r get k s t b a).bind (finishMore r get u) := by
  induction k generalizing s t b a with
  | zero =>
    by_cases h : t ≤ a.length
    · rw [splitSaved r get _ _ _ _ _ _ h]
      have z := savedOnly r get (⟨0,s,b,a⟩ : Cursor V) t h
      unfold resumeCursor at z
      rw [z]
      rfl
    · have f : ¬t+u ≤ a.length := by omega
      simp [drain,h,f,finishMore,resumeCursor,prepend]
  | succ k ih =>
    by_cases h : t ≤ a.length
    · rw [splitSaved r get _ _ _ _ _ _ h]
      have z := savedOnly r get (⟨k+1,s,b,a⟩ : Cursor V) t h
      unfold resumeCursor at z
      rw [z]
      rfl
    · have f : ¬t+u ≤ a.length := by omega
      rw [drain,if_neg f,drain,if_neg h]
      cases e : get s with
      | none => rfl
      | some v =>
        let c := push b s v
        let m := newp r c.left c.right s
        have q := ih (s+1) (t-a.length) c m
        rw [show t+u-a.length = t-a.length+u by omega]
        simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
        rw [q]
        cases d : drain r get k (s+1) (t-a.length) c m with
        | none => rfl
        | some z =>
          cases y : resumeCursor r get z.2 u <;> simp [finishMore,y,prepend,List.append_assoc]
#print axioms drainMore
end Uniform2754.Calls.Stream
