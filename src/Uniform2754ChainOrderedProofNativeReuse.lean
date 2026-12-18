import Uniform2754ChainOrderedProofNativeRates3c3
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Rim
open Contacts Paths Finset Batch
open Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

/-- The degree of the source deck can exceed the active degree of the terminal page. -/
def cut (A : Deck) (N n : ℕ) : Library 28 := fun k i e l f s =>
  if k+e+l≤n then Sparse.lastRate A N k e l i f s.val else Ending.small 3 k i e l f s

def Valid (A : Deck) (N n : ℕ) := cut A N n = sliced 3

theorem valid {A : Deck} {N n : ℕ} (ok : Agrees A N 16 8) (lo : n≤N) (hi : N≤28) :
    Valid A N n := by
  unfold Valid
  funext k i e l f s
  unfold cut
  split
  · exact (Sparse.lastRateOK (k:=k) (e:=e) (l:=l) ok hi (by omega) i f s).symm
  rw [Ending.smallEq]

def same (A : Deck) (N : ℕ) (B : Deck) (M n : ℕ) :=
  ∀ k e l : Fin (n+1), k.val+e.val+l.val≤n → ∀ (i f : Bool) (s : Fin (n+1)),
    Sparse.lastRate A N k.val e.val l.val i f s.val =
      Sparse.lastRate B M k.val e.val l.val i f s.val

instance (A : Deck) (N : ℕ) (B : Deck) (M n : ℕ) : Decidable (same A N B M n) := by
  unfold same
  infer_instance

theorem transfer {A B : Deck} {N M n : ℕ} (h : same A N B M n) (ok : Valid B M n) :
    Valid A N n := by
  unfold Valid at *
  rw [←ok]
  funext k i e l f s
  unfold cut
  by_cases h0 : k+e+l ≤ n
  · rw [if_pos h0,if_pos h0]
    by_cases h1 : s.val ≤ n
    · exact h ⟨k,by omega⟩ ⟨e,by omega⟩ ⟨l,by omega⟩ h0 i f ⟨s.val,by omega⟩
    simp only [Sparse.lastRate,if_neg (show ¬s.val≤k+e+l by omega)]
  rw [if_neg h0,if_neg h0]

def direct (p : Fin 44) (b : Fin 11) (u n : ℕ) (A : Deck) (N : ℕ) : Sheet where
  kept := fun i w => toll u b.val n w.k (Packed.detail u b.val n w)
    (Invoice.ready n p n w) (cut A N n w.k i)
  other := fun i k r => toll u b.val n k (Packed.pool u b.val n k r)
    (Invoice.readyPool n p n r) (cut A N n k i)

theorem directEq (p : Fin 44) (b : Fin 11) (u n : ℕ) {A : Deck} {N : ℕ}
    (ok : Valid A N n) :
    direct p b u n A N = Census.readySheet p b 3 u n := by
  rw [←skimEq]
  unfold Valid at ok
  simp only [direct,skim,ok]
#print axioms directEq
#print axioms transfer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Rim
