import Uniform2754ChainCompactFullVectorLaw
import Uniform2754ChainCompactFullVectorEntries
namespace Uniform2754.ChainCompact.Full.Vector
set_option maxHeartbeats 480000
set_option maxRecDepth 5500

def amount (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (t l : ℕ) (boost high : Bool) :=
  choose (fun r => vector blob p q u b s t l r high) l boost

theorem amount_eq (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (t l : ℕ) (boost high : Bool) (hk : s.k+t+l ≤ 8) (hm : t+l ≤ 4) :
    amount blob p q u b s t l boost high = pack
      (fun i => Batch.amount blob p q u b s i t l boost high) :=
  choose_eq (fun r => vector blob p q u b s t l r high)
    (fun r i => Batch.fastRole blob p q u b s i t l r high) l boost
    (fun r => vector_eq blob p q u b s t l r high hk hm)
    (fun r => fast_lt blob p q u b s t l r high hk)

#print axioms amount_eq
end Uniform2754.ChainCompact.Full.Vector
