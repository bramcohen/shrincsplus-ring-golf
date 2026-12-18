import Uniform2754ChainPrefixProofAffine
import Uniform2754ChainPrefixProofMatRow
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





namespace Third
def seat (b : Fin 11) (x y z : ℕ) :=
  archive b 2 (clipped b 2 ![x,y,z,0])
def row (m e : Masks.Mask) (x y z : ℕ) :=
  let w := marg3 b.val x y z
  if w=0 then 0 else w *
    calcCol b 2 p R T L neg (seat b x y z) (markSlot b.val ![x,y,z,0]) m e

theorem rowEq (m e : Masks.Mask) (x y z : ℕ) :
    marg3 b.val x y z * seenCol b 2 p R T L neg m e x y z 0 =
      row b p R T L neg m e x y z := by
  rw [calcColEq,row]
  split
  · rename_i h
    rw [h,zero_mul]
  rfl

def part (i a j : Bool) :=
  (FastRows.total (fun x => FastRows.total (fun y =>
    FastRows.total (row b p R T L neg ![i,a,j,false] ![a,j,false,false] x y) 10) 10) 10).toNat

def run (i flag : Bool) :=
  (if flag then part b p R T L neg i true true + part b p R T L neg i true false +
    part b p R T L neg i false true else 0) +
  (if i=flag then part b p R T L neg i false false else 0)

theorem runEq (i flag : Bool) :
    fastBatch b 2 p R T L neg i flag = run b p R T L neg i flag := by
  cases flag <;> simp [fastBatch,trio,flagWord,fitWord,shortTotal,run,part,rowEq,add_assoc]

def record (e l : ℕ) (i flag : Bool) :=
  let r := fun j : Bool => if j then l else e
  let X := run b r 1 1 L neg i flag + 1
  (X,run b r X (X^(L+e+l+1)) L neg i flag)

theorem recordEq (e l : ℕ) (i flag : Bool) :
    (baseAt b 2 L neg e l i flag,storage b 2 L neg e l i flag) = record b L neg e l i flag := by
  rw [fastStoreEq]
  simp only [fastBase,fastStorage,runEq,record]

def grab (k e l s : ℕ) (i flag neg : Bool) :=
  let (X,Z) := record 8 (28-(e+l)) neg e l i flag
  ((Z / (X^29)^k) % X^29) / X^s % X

theorem grabEq (e l : ℕ) (h : e+l ≤ 28) (i flag : Bool) (s : ℕ) :
    readShort 8 2 k (28-(e+l)) neg e l i flag s = grab k e l s i flag neg := by
  have eq := recordEq 8 (28-(e+l)) neg e l i flag
  have a := congrArg Prod.fst eq
  have d := congrArg Prod.snd eq
  simp only [Prod.fst,Prod.snd] at a d
  simp only [readShort,grab,a,d,Kernel.unpackAt,show 28-(e+l)+e+l+1=29 by omega]

#print axioms grabEq
end Third
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

