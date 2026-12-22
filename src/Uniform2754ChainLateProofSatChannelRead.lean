import Uniform2754ChainLateProofSatTailRead
import Uniform2754LateProductRateTransfer
import Uniform2754ChainPrefixProofSparseFourth

namespace Uniform2754.LateProduct.Fast
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Forest.Single.Prefix Mixed.Kernel
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

private theorem read_cell {u b k e l s : ℕ} {i o : Bool} (a : Fin 3)
    (h : k+e+l ≤ 28) (hs : s ≤ k+e+l) :
    K u b k e l i o a.val s = Mixed.Kernel.channel u b k (lanes e l) i o s a := by
  rw [← Mixed.Kernel.fetchEq u b e l (28-(e+l)) i o a k s (by omega) hs]
  simp only [K, Raw.readRate, Uniform2754.LateProduct.rates, Mixed.Kernel.fetch, Mixed.Kernel.slab, Mixed.Kernel.radixFor, unpackAt,
    show 28-(e+l)+e+l+1 = 29 by omega]
  rfl

theorem channel_read {u b k e l t s : ℕ} {i o : Bool} {A : Deck}
    (checked : FixedMatrices) (ok : Agrees A 28 u b)
    (hu : Width u) (h : k+e+l ≤ 28) (ht : t < 3) (hs : s ≤ k+e+l)
    (hl : 8 ≤ b → k+e+l ≤ 10) (first : b=0 → i=false ∧ e+l=0)
    (lines : ℕ → Tail.Line) (valid : ∀ {x}, x ≤ 10 → Tail.Valid x (lines x)) :
    (if b < 8 then Raw.readRate (cache u b e l i o t) k s
     else Raw.readRate (2^544, lines e l i o t) k s) = atCell A 28 k e l i o t s := by
  let a : Fin 3 := ⟨t,ht⟩
  refine Eq.trans ?_ (Sparse.atAgreed ok i o a h hs).symm
  split
  · rename_i hb
    exact (cache_read_of_matrices (o := o) checked hu hb h ht hs first).trans
      (read_cell a h hs)
  · rename_i hb
    have le := Nat.le_of_not_lt hb
    have small := hl le
    exact Tail.read (valid (by omega : e ≤ 10)) le small hs a

#print axioms channel_read
end Uniform2754.LateProduct.Fast
