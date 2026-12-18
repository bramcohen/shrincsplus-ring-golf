import Uniform2754ImagesSupply
namespace Uniform2754.Calls.Stream
variable {V : Type} (r : V → V → Bool) (get : ℕ → Option V)
theorem advanceOne (d c : Cursor V) (xs : List (V × V))
    (i : ℕ) (x : V × V) (q : xs[i]? = some x)
    (h : resumeCursor r get d i = some (xs.take i,c)) (e : supplies r get d xs) :
    ∃ y,resumeCursor r get c 1 = some ([x],y) ∧
      resumeCursor r get d (i+1) = some (xs.take (i+1),y) := by
  obtain ⟨hi,hx⟩ := List.getElem?_eq_some_iff.mp q
  obtain ⟨y,a⟩ := e (i+1) hi
  refine ⟨y,?_,a⟩
  rw [resumeCursor] at h
  rw [resumeCursor,drainMore,h,Option.bind_some,finishMore,
    List.take_succ_eq_append_getElem hi,hx] at a
  cases z : resumeCursor r get c 1 with
  | none => rw [z] at a;contradiction
  | some w =>
    rw [z,Option.map_some] at a
    have k := Option.some.inj a
    have l : xs.take i ++ w.1 = xs.take i ++ [x] := congrArg Prod.fst k
    have b := congrArg Prod.snd k
    exact congrArg some (Prod.ext (List.append_cancel_left l) b)
#print axioms advanceOne
end Uniform2754.Calls.Stream
