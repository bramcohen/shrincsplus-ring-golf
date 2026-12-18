import Uniform2754ImagesDrainProgress
import Uniform2754ImagesDrainBatches
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
variable {V : Type} (r : V → V → Bool) (get : ℕ → Option V)
theorem resumeProgress (d : Cursor V) (ts : List ℕ) (z : Reply V)
    (h : batches r get ts d = some z) :
    d.position ≤ z.2.position ∧ z.2.position + z.2.fuel = d.position + d.fuel ∧
      ∀ i, d.position ≤ i → i < z.2.position → (get i).isSome := by
  rw [allBatches] at h
  exact progress r get _ _ _ _ _ _ h

theorem resumeFull (d : Cursor V) (ts us : List ℕ) (z w : Reply V)
    (a : batches r get ts d = some z) (b : batches r get us z.2 = some w) :
    batches r get (ts ++ us) d = some (z.1 ++ w.1,w.2) ∧
      d.position ≤ z.2.position ∧ z.2.position ≤ w.2.position ∧
      (z.2.position-d.position)+(w.2.position-z.2.position) = w.2.position-d.position := by
  have e := (resumeProgress r get d ts z a).1
  have f := (resumeProgress r get z.2 us w b).1
  refine ⟨?_,e,f,by omega⟩
  rw [allBatches,resumeCursor] at a
  rw [allBatches] at b
  rw [allBatches,List.sum_append,resumeCursor,drainMore,a,Option.bind_some,finishMore,b]
  rfl
#print axioms resumeFull
end Uniform2754.Calls.Stream
