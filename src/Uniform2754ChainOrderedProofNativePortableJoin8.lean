import Uniform2754ChainOrderedProofNativeUniversalJoin
import Uniform2754ChainOrderedProofNativeNine8
import Uniform2754ChainOrderedProofNativePortableQ8P35
import Uniform2754ChainOrderedProofNativePortableQ8P39
import Uniform2754ChainOrderedProofNativePortableQ8P43
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Final8
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 300000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 20000000
set_option Elab.async false
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
def sheets (p : Fin 44) (u : ℕ) := Census.readySheet p (blockAt p) (p.val%4) u 8
def joined : Joined sheets :=
  ⟨Nine8.terminals,Nine8.terminalPrices,
   Memo.Portable.Q8P35.page,
   Memo.Portable.Q8P39.page,
   Memo.Portable.Q8P43.page,
   Memo.Portable.Q8P35.price,
   Memo.Portable.Q8P39.price,
   Memo.Portable.Q8P43.price⟩
def terminals := joined.terminals
theorem terminalPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) :
    Checks (terminals p) (sheets p u) := joined.terminalPrices u p hp
theorem roundedPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) :
    Checks (allowRounded 8 (terminals p)) (rounded 8 (terminals p) (sheets p u)) :=
  joined.roundedPrices 8 u p hp
#print axioms roundedPrices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Final8
