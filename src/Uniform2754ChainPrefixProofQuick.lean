import Uniform2754ChainPrefixProofFoldWord
import Alias29ContactsPairGatherRead
import Uniform2754ChainRepairGapClipGrow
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
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

open _root_.Alias29 RapidRank
variable (T L : ℕ) (d : Mask) (neg : Bool)



def fastBatch (i flag : Bool) :=
  trio (fun a x r =>
    let m : Masks.Mask := ![i,a,x,r]
    let d : Masks.Mask := ![a,x,r,false]
    if flagWord m = flag ∧ fitWord c d then (shortTotal b c p R T L neg m d).toNat else 0)

theorem fastBatchEq (i flag : Bool) :
    batchSum b c p R T L i flag neg = fastBatch b c p R T L neg i flag := by
  simp only [batchSum,batchTerm,shortTotalEq,fastBatch]

variable (e l : ℕ) (i flag : Bool)
def fastBase :=
  fastBatch b c (fun j => if j then l else e) 1 1 L neg i flag + 1

def fastStorage :=
  let X := fastBase b c L neg e l i flag
  fastBatch b c (fun j => if j then l else e) X (X^(L+e+l+1)) L neg i flag

theorem fastStoreEq :
    (baseAt b c L neg e l i flag,storage b c L neg e l i flag) =
    (fastBase b c L neg e l i flag,fastStorage b c L neg e l i flag) := by
  simp only [baseAt,storage,fastBatchEq,fastBase,fastStorage]

#print axioms fastStoreEq
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

