import Uniform2754CallsOffers
namespace Uniform2754.Calls.Stream
variable {I V : Type} (G A : V → Bool) (f : I → V)
theorem walkPrefix (xs : List I) (k : ℕ) :
    walk G A f (xs.take (walk G A f xs k).1) k = walk G A f xs k := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [walk]
      split
      · rename_i e
        simp [walk,e]
      · rename_i e
        simp only [List.take_succ_cons,walk,if_neg e,ih]
#print axioms walkPrefix
end Uniform2754.Calls.Stream
