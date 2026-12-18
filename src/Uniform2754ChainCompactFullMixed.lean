import Uniform2754ChainCompactFullBatch
import Uniform2754ChainCompactRows
import Uniform2754ChainCompactStore
namespace Uniform2754.ChainCompact.Full.Pilot
open ChainDetailed
set_option maxHeartbeats 10000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 200000

def run (n : ℕ) :=
  (List.range n).all fun i =>
    Batch.test Page.Rows.blob (Page.Dataset.store 8 16) 8 16 5 ⟨2,0,0,2,1⟩ i false && Batch.test Page.Rows.blob (Page.Dataset.store 8 16) 8 16 5 ⟨2,0,0,2,1⟩ i true

theorem both : run 66 = true := by decide +kernel

theorem actual (i : ℕ) (hi : i < 66) :
    Selection.Q (rates 8 16 5 (A 16 5 2) ⟨2,0,0,2,1⟩)
      (prices Page.Rows.blob (Page.Dataset.store 8 16) 8 16 5 ⟨2,0,0,2,1⟩ i) 1 ≤
      Page.price (Page.Dataset.store 8 16) 8 5 ⟨2,0,0,2,1⟩ i := by
  refine bound Page.Rows.blob (Page.Dataset.store 8 16) 8 16 5 ⟨2,0,0,2,1⟩ i
    (by left; rfl) (by decide) (by decide +kernel) ?_
  have h := List.all_eq_true.mp both i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at h
  intro high _
  rw [← Batch.test_eq _ _ _ _ _ _ _ _ hi]
  cases high
  · exact h.1
  · exact h.2

#print axioms actual
end Uniform2754.ChainCompact.Full.Pilot
