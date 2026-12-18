import Uniform2754ImagesLazyRead
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
variable {V : Type} (r : V → V → Bool) (l u : List V)

theorem prefixStep (i j s : ℕ) (hi : (s+2)/2 ≤ i) (hj : (s+1)/2 ≤ j) :
    newp r (l.take i) (u.take j) s = newp r l u s := by
  unfold newp
  split
  · rw [List.getElem?_take,if_pos (by omega)]
    simp only [List.take_take,min_eq_left (show s/2 ≤ j by omega)]
  · rw [List.getElem?_take,if_pos (by omega)]
    simp only [List.take_take,min_eq_left (show s/2+1 ≤ i by omega)]

theorem prefixRead (i j k s t : ℕ)
    (hi : (scan r l u k s t+1)/2 ≤ i) (hj : scan r l u k s t/2 ≤ j) :
    readPairs r (l.take i) (u.take j) k s t = readPairs r l u k s t := by
  have lower (n a b : ℕ) : a ≤ scan r l u n a b := by
    induction n generalizing a b with
    | zero => exact le_rfl
    | succ n ih =>
      rw [scan]
      split
      · exact le_rfl
      · exact (Nat.le_succ _).trans (ih _ _)
  induction k generalizing s t with
  | zero => rfl
  | succ k ih =>
    rw [readPairs,readPairs]
    split
    · rfl
    · rename_i h
      rw [scan,if_neg h] at hi hj
      have := lower k (s+1) (t-(newp r l u s).length)
      rw [prefixStep r l u i j s (by omega) (by omega)]
      simp only [ih _ _ hi hj]
#print axioms prefixRead
end Uniform2754.Calls.Stream
