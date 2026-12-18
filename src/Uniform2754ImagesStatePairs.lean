import Uniform2754ImagesStateMachine
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
variable {V W : Type} (r : V → V → Bool)
theorem pairsAvailable (l u : List V) (cap : ℕ) (hl : l.length = cap) (hu : u.length = cap) :
    supplies r (pull l u) (startCursor cap) (disc r l u (cap+cap)) := by
  intro t _
  have z := observeBatches r (pull l u) [t] cap
  rw [allBatches,List.sum_singleton] at z
  have f := feed_ok r l u (hl.trans hu.symm) (cap+cap) 0 t (by omega)
  rw [show loaded l u 0 = ⟨[],[]⟩ by simp [loaded]] at f
  rw [f,show cap+cap = l.length+u.length by omega,exactRead,hl,hu] at z
  cases a : resumeCursor r (pull l u) (startCursor cap) t with
  | none => rw [a] at z;contradiction
  | some v =>
    rw [a,Option.map_some] at z
    have d := congrArg Prod.snd (Option.some.inj z)
    exact ⟨v.2,congrArg some (Prod.ext d rfl)⟩

theorem pairMachine (l u : Machine V) (cap n : ℕ) (f : V × V → W)
    (xs ys : List V) (hl : xs.length = cap) (hu : ys.length = cap)
    (a : realizes l xs) (b : realizes u ys) :
    realizes (mapFeed r f cap (weave l u)) (((disc r xs ys (cap+cap)).take n).map f) := by
  obtain ⟨P,h⟩ := woven a b
  apply mapFeed_ok _ _ _ _ P h
  intro i hi
  rw [List.length_take] at hi
  rw [List.take_take,min_eq_left (le_trans hi (min_le_left ..))]
  exact pairsAvailable r xs ys cap hl hu i (le_trans hi (min_le_right ..))
#print axioms pairMachine
end Uniform2754.Calls.Stream
