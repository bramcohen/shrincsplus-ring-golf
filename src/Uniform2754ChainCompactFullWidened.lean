import Uniform2754ChainCompactFullVectorLaw
import Uniform2754ChainCompactFullVectorEntries
import Uniform2754SmallWiden
namespace Uniform2754.ChainCompact.Full.Widened
set_option maxHeartbeats 750000
set_option maxRecDepth 11000
def vector (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (t l r : ℕ) (high : Bool) :=
 if b=10 then Vector.vector blob p q u b s t l r high
 else Small.Widen.fast (Cell.batch (Batch.entries blob p q u b s.k s.x s.y (t+l) r high))
theorem eq (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
  (t l r : ℕ) (high : Bool) :
  vector blob p q u b s t l r high = Vector.vector blob p q u b s t l r high := by
 by_cases z : b=10
 · exact if_pos z
 · rw [vector,if_neg z,Vector.vector,if_neg z]
   exact Small.Widen.fast_eq _
end Uniform2754.ChainCompact.Full.Widened
