import Uniform2754ImagesStateBack
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
variable {V : Type} (r : V → V → Bool) (l u : List V)
theorem appendPair {cap i : ℕ} (hl : l.length ≤ cap) (hu : u.length ≤ cap)
    (c d : Cursor V) (a : List (V × V)) (x : V × V) (g : a.length = i)
    (e : resumeCursor r (pull l u) (startCursor cap) i = some (a,c))
    (f : resumeCursor r (pull l u) c 1 = some ([x],d)) :
    resumeCursor r (pull l u) (startCursor cap) (i+1) = some (a++[x],d) ∧
    (disc r l u (l.length+u.length))[i]? = some x := by
  have y : resumeCursor r (pull l u) (startCursor cap) (i+1) = some (a++[x],d) := by
    rw [resumeCursor] at e
    rw [resumeCursor,drainMore,e,Option.bind_some,finishMore]
    simp [f,prepend]
  have eq := (backExact r l u cap (i+1) hl hu _ y).2
  change a++[x] = _ at eq
  have p := congrArg (fun t : List (V × V) => t[i]?) eq
  simp only [List.getElem?_take,if_pos (Nat.lt_succ_self i)] at p
  rw [←g] at p
  exact ⟨y,by rw [←g,←p];simp⟩
#print axioms appendPair
end Uniform2754.Calls.Stream
