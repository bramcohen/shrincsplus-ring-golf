import Uniform2754ChainOrderedProofNativeUniversalJoin
import Uniform2754ChainOrderedProofNativeNine7
import Uniform2754ChainOrderedProofNativePortableQ7P35
import Uniform2754ChainOrderedProofNativePortableQ7P39
import Uniform2754ChainOrderedProofNativePortableQ7P43
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Final7
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 300000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 20000000
set_option Elab.async false
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
def sheets (p : Fin 44) (u : ℕ) := Census.readySheet p (blockAt p) (p.val%4) u 7
def joined : Joined sheets :=
  ⟨Nine7.terminals,Nine7.terminalPrices,
   Memo.Portable.Q7P35.page,
   Memo.Portable.Q7P39.page,
   Memo.Portable.Q7P43.page,
   Memo.Portable.Q7P35.price,
   Memo.Portable.Q7P39.price,
   Memo.Portable.Q7P43.price⟩
def terminals := joined.terminals
theorem terminalPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) :
    Checks (terminals p) (sheets p u) := joined.terminalPrices u p hp
theorem roundedPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) :
    Checks (allowRounded 7 (terminals p)) (rounded 7 (terminals p) (sheets p u)) :=
  joined.roundedPrices 7 u p hp
#print axioms roundedPrices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Final7
