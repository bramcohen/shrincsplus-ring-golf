import Uniform2754ChainCompactFullNoGuard
import Uniform2754ChainCompactFullMask
namespace Uniform2754.ChainCompact.Full.Vector
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def panel (f : ℕ → ℕ) := End.assemble 1536 f 66

theorem panel_eq (f : ℕ → ℕ) : panel f = pack f :=
  End.assemble_eq 1536 66 f

def vector (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (t l r : ℕ) (high : Bool) :=
  if b=10 then panel (fun i => role blob p q u b s i t l r high)
  else panel (fieldAt 480 (Cell.batch (Batch.entries blob p q u b s.k s.x s.y (t+l) r high)))

theorem vector_eq (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (t l r : ℕ) (high : Bool) (hk : s.k+t+l ≤ 8) (hm : t+l ≤ 4) :
    vector blob p q u b s t l r high =
      pack (fun i => Batch.fastRole blob p q u b s i t l r high) := by
  by_cases z : b=10
  · rw [vector,if_pos z,panel_eq]
    apply congrArg pack
    funext i
    rw [Batch.fastRole,if_pos z]
  · rw [vector,if_neg z,panel_eq]
    apply congrArg pack
    funext i
    rw [Batch.fastRole,if_neg z,Batch.safe_fast _ _ _ _ _ _ _ _ _ _ _ (by omega) hm]

#print axioms vector_eq
end Uniform2754.ChainCompact.Full.Vector
