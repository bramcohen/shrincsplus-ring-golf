import Uniform2754ChainOrderedProofNativeUniversalJoin
import Uniform2754ChainOrderedProofNativeNine22
import Uniform2754ChainOrderedProofNativePortableJointQ22P35
import Uniform2754ChainOrderedProofNativePortableJointQ22P39
import Uniform2754ChainOrderedProofNativePortableJointQ22P43
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Final22
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
def sheets := Memo.Joint.target Gather.Universal.Late.fourth 3 22
theorem earlier (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (Nine22.terminals p) (sheets p u) := by
  rw [sheets,Memo.Joint.earlier _ _ _ _ _ h]
  exact Nine22.terminalPrices u p hp h
def joined : Joined sheets :=
  ⟨Nine22.terminals,earlier,
   Memo.Portable.Q22P35.page,
   Memo.Portable.Q22P39.page,
   Memo.Portable.Q22P43.page,
   Memo.Portable.Q22P35.price,
   Memo.Portable.Q22P39.price,
   Memo.Portable.Q22P43.price⟩
def terminals := joined.terminals
theorem terminalPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) :
    Checks (terminals p) (sheets p u) := joined.terminalPrices u p hp
theorem roundedPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) :
    Checks (allowRounded 22 (terminals p)) (rounded 22 (terminals p) (sheets p u)) :=
  joined.roundedPrices 22 u p hp
#print axioms roundedPrices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Final22
