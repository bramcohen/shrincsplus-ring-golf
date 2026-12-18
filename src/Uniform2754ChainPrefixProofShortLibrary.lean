import Uniform2754ChainPrefixProofCommon
import Uniform2754ChainPrefixProofShortJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF

def packedLibrary (N : ℕ) (c : ℕ) : Library N :=
  fun k i e l flag j =>
    if k+e+l ≤ N then
      readShort 8 c k (N-(e+l)) false e l i flag j.val -
        readShort 8 c k (N-(e+l)) true e l i flag j.val
    else library N 8 c k i e l flag j

theorem packedLibraryEq (N : ℕ) (hb : 8 ≤ b.val) (hc : c<4) :
    library N b c = packedLibrary N c := by
  funext k i e l flag j
  have z : pair b c k e l i flag = pair 8 c k e l i flag := by
    funext neg R
    exact sharedBits hb c k _ R i flag neg
  unfold packedLibrary library
  rw [z]
  split
  · rename_i h
    have w : k ≤ N-(e+l) := by omega
    have hj : j.val ≤ N-(e+l)+e+l := by omega
    rw [jointRead _ _ _ _ false _ _ _ _ (by decide) hc w _ hj,
        jointRead _ _ _ _ true _ _ _ _ (by decide) hc w _ hj]
    rfl
  rfl

#print axioms packedLibraryEq
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

