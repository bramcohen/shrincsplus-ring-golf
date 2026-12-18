import Uniform2754ChainPrefixProofFetch
import Uniform2754ChainPrefixProofRealize
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

abbrev Schedule := Bool → Window → ℕ
abbrev Reserve := Bool → ℕ → ℕ → ℕ
def detailTable (Q : Schedule) : Table := fun i _ => Q i
def poolTable (P : Reserve) : Pool := fun i _ => P i

def applyRow (u b k e l L : ℕ) (i : Bool) (F : Bool → ℕ → ℕ → ℕ) :=
  ∑ s ∈ range (k+e+l+1), ∑ a : Fin 3, ∑ o : Bool, fetch u b e l L i o a k s * F o a.val s

theorem exactFine (u b n e l L : ℕ) (w : Window) (i j : Bool) (Q : Schedule) (h : w.k ≤ L) :
    fineSum u b n w i j (detailTable Q) e l =
      applyRow u b w.k e l L i (fun o a s => Q o (move w n (w.k+e+l) s a)) :=
  collect u b e l L i w.k h (fun o a s => Q o (move w n (w.k+e+l) s a))

theorem exactPool (u b n k r e l L : ℕ) (i j : Bool) (B : Reserve) (h : k ≤ L) :
    poolSum u b n k r i j (poolTable B) e l =
      applyRow u b k e l L i (fun o _ s => B o s (min (n-s) (r+(k+e+l-s)))) :=
  collect u b e l L i k h (fun o _ s => B o s (min (n-s) (r+(k+e+l-s))))

#print axioms exactFine
#print axioms exactPool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
