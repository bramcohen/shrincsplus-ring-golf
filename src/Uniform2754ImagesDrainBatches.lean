import Uniform2754ImagesDrainResume
import Uniform2754ImagesDrainValue
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
variable {V : Type} (r : V → V → Bool) (get : ℕ → Option V)

def batches : List ℕ → Cursor V → Option (Reply V)
  | [],d => some ([],d)
  | t::ts,d => (resumeCursor r get d t).bind fun z =>
      (batches ts z.2).map (prepend z.1)

theorem allBatches (ts : List ℕ) (d : Cursor V) :
    batches r get ts d = resumeCursor r get d ts.sum := by
  induction ts generalizing d with
  | nil =>
    rw [List.sum_nil,savedOnly _ _ _ _ (Nat.zero_le _)]
    simp [batches]
  | cons t ts ih =>
    rw [batches,List.sum_cons,resumeCursor,resumeCursor,drainMore]
    simp only [ih]
    rfl

theorem observeBatches (ts : List ℕ) (n : ℕ) :
    (batches r get ts (startCursor n)).map observe =
      feed r get (n+n) 0 ts.sum ⟨[],[]⟩ := by
  rw [allBatches,resumeCursor,drainValue]
  simp [startCursor]
#print axioms allBatches
#print axioms observeBatches
end Uniform2754.Calls.Stream
