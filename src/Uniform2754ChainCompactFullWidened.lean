import Uniform2754ChainCompactFullVector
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

def amount (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (t l : ℕ) (boost high : Bool) :=
  Vector.choose (fun r => vector blob p q u b s t l r high) l boost

theorem amount_eq (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (t l : ℕ) (boost high : Bool) (hk : s.k+t+l ≤ 8) (hm : t+l ≤ 4) :
    amount blob p q u b s t l boost high = Vector.pack
      (fun i => Batch.amount blob p q u b s i t l boost high) :=
  Vector.choose_eq (fun r => vector blob p q u b s t l r high)
    (fun r i => Batch.fastRole blob p q u b s i t l r high) l boost
    (fun r => (eq blob p q u b s t l r high).trans (Vector.vector_eq blob p q u b s t l r high hk hm))
    (fun r => Vector.fast_lt blob p q u b s t l r high hk)

#print axioms amount_eq
end Uniform2754.ChainCompact.Full.Widened
