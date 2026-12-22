import Uniform2754LateProductRateProject
import Uniform2754ChainPrefixProofMatRow

namespace Uniform2754.LateProduct.Fast
open Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Forest.Single.Prefix Mixed.Kernel
open _root_.Alias29.Radix
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

private theorem same_matrix : Raw.matrix = Mixed.Kernel.matrix := by
  have q : Raw.quoted = Mixed.Kernel.quoted := by rfl
  funext u b e l R T L i o t
  simp only [Raw.matrix,Mixed.Kernel.matrix,q]

/-- The same coefficients can be read in any radix above each channel sum. -/
theorem read_fixed {u b k e l s R : ℕ} {i o : Bool} {t : Fin 3}
    (h : k+e+l ≤ 28) (hs : s ≤ k+e+l)
    (hr : ∀ j ≤ 28-(e+l), Mixed.Kernel.channelEval u b j (lanes e l) i o t 1 < R) :
    Raw.readRate (R, Raw.matrix u b e l R (R^29) (28-(e+l)) i o t.val) k s =
      K u b k e l i o t.val s := by
  let L := 28-(e+l)
  have len : L+e+l+1 = 29 := by unfold L; omega
  have hk : k ≤ L := by unfold L; omega
  have pos : 1 ≤ R := Nat.le_trans (Nat.succ_pos _) (hr k hk)
  have eq := matrixRead u b e l R (R^29) L i o t k hk pos (by rw [len])
    hr
  have src : K u b k e l i o t.val s = fetch u b e l L i o t k s := by
    simp only [K,Raw.readRate,rates,same_matrix,fetch,slab,radixFor,unpackAt,L,
      show 28-(e+l)+e+l+1 = 29 by omega]
  have z := (congrArg (fun x => unpack R x s) eq).trans
    (readChannel u b k (lanes e l) i o t R s (hr k hk) (Nat.lt_succ_of_le hs))
  refine Eq.trans ?_ (z.trans (src.trans (fetchEq u b e l L i o t k s hk hs)).symm)
  simp only [Raw.readRate,same_matrix,unpackAt,L]

#print axioms read_fixed
end Uniform2754.LateProduct.Fast
