import Uniform2754ChainOrderedProofNativeRateBook
import Uniform2754ChainPrefixProofSparseFourth
import Uniform2754ChainPrefixProofDeckB5N3
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Rates3c3
open Contacts Paths Finset Batch
open Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

def rates (A : Deck) (N : ℕ) : Library 28 := fun k i e l f s =>
  if k+e+l≤N then Sparse.lastRate A N k e l i f s.val else Ending.small 3 k i e l f s

theorem ratesEq {A : Deck} {N : ℕ} (ok : Agrees A N 16 8) (hn : N≤28) :
    rates A N=sliced 3 := by
  funext k i e l f s
  unfold rates
  split
  · next h => exact (Sparse.lastRateOK ok hn h i f s).symm
  rw [Ending.smallEq]

def direct (p : Fin 44) (b : Fin 11) (u n : ℕ) (A : Deck) (N : ℕ) : Sheet where
  kept := fun i w => toll u b.val n w.k (Packed.detail u b.val n w)
    (Invoice.ready n p n w) (rates A N w.k i)
  other := fun i k r => toll u b.val n k (Packed.pool u b.val n k r)
    (Invoice.readyPool n p n r) (rates A N k i)

theorem directEq (p : Fin 44) (b : Fin 11) (u n : ℕ) {A : Deck} {N : ℕ}
    (ok : Agrees A N 16 8) (hn : N≤28) :
    direct p b u n A N = Census.readySheet p b 3 u n := by
  rw [←skimEq]
  simp only [direct,skim,ratesEq ok hn]
#print axioms directEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Rates3c3
