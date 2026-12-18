import Uniform2754ImagesDrainCursor
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
variable {V : Type} (r : V → V → Bool) (get : ℕ → Option V)
def supplies (d : Cursor V) (xs : List (V × V)) :=
  ∀ i, i ≤ xs.length → ∃ c, resumeCursor r get d i = some (xs.take i,c)

theorem supplyNext {d : Cursor V} {x : V × V} {xs : List (V × V)}
    (e : supplies r get d (x::xs)) :
    ∃ c, resumeCursor r get d 1 = some ([x],c) ∧ supplies r get c xs := by
  obtain ⟨c,a⟩ := e 1 (by simp)
  change resumeCursor r get d 1 = some ([x],c) at a
  refine ⟨c,a,?_⟩
  intro i hi
  obtain ⟨b,q⟩ := e (1+i) (by simp;omega)
  rw [resumeCursor] at a
  rw [resumeCursor,drainMore,a,Option.bind_some,finishMore] at q
  cases u : resumeCursor r get c i with
  | none => rw [u] at q;contradiction
  | some z =>
    rw [u,Option.map_some,show 1+i = i+1 by omega,List.take_succ_cons] at q
    have j := congrArg Prod.fst (Option.some.inj q)
    have k : z.1 = xs.take i := List.cons.inj j |>.2
    exact ⟨z.2,by rw [←k]⟩
#print axioms supplyNext
end Uniform2754.Calls.Stream
