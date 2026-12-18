import Uniform2754ChainPrefixProofSliced
import Uniform2754ChainPrefixProofMatRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
open Finset Contacts Paths _root_.Alias29.Radix
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000


def lastRate (A : Deck) (N k e l : ℕ) (i flag : Bool) (s : ℕ) :=
  if s ≤ k+e+l then
    let read := atCell A N k e l i true
    if flag then read 2 s else read 0 s + 2*read 1 s
  else 0

theorem atAgreed {A : Deck} {N u b : ℕ} (ok : Agrees A N u b)
    {k e l : ℕ} (i o : Bool) (t : Fin 3) {s : ℕ} (h : k+e+l ≤ N)
    (hs : s ≤ k+e+l) :
    atCell A N k e l i o t.val s = channel u b k (lanes e l) i o s t := by
  rw [←fetchEq u b e l (N-(e+l)) i o t k s (by omega) hs]
  rw [atCell,ok e l (by omega)]
  simp only [fetch,unpackAt,show N-(e+l)+e+l+1=N+1 by omega]

theorem lastRateOK {A : Deck} {N : ℕ} (ok : Agrees A N 16 8)
    (hn : N≤28) {k e l : ℕ} (h : k+e+l≤N) (i flag : Bool) (s : Fin 29) :
    Ending.sliced 3 k i e l flag s = lastRate A N k e l i flag s.val := by
  simp only [Ending.sliced,show k+e+l≤28 by omega,if_true,Ending.fourth,lastRate]
  split
  · rename_i hs
    have eq (t : Fin 3) :
        fetch 16 8 e l (28-(e+l)) i true t k s.val = atCell A N k e l i true t.val s.val :=
      (fetchEq 16 8 e l (28-(e+l)) i true t k s.val (by omega) hs).trans (atAgreed ok i true t h hs).symm
    simp only [eq]
    <;> rfl
  rfl
#print axioms lastRateOK
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
