import Uniform2754ChainPrefixProofHeadCosts
import Uniform2754ChainPrefixProofShortLibrary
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





variable (e l : ℕ) (i flag : Bool)
theorem headSlots (h : ¬(i=flag ∧ neg=false ∧ l=0)) :
    (baseAt b 0 L neg e l i flag,storage b 0 L neg e l i flag) = (1,0) := by
  rw [fastStoreEq]
  simp only [fastBase,fastStorage,headBatch,if_true,h,if_false,zero_add]

theorem headSkip (h : ¬(i=flag ∧ neg=false ∧ l=0)) (s : ℕ) :
    readShort b 0 k L neg e l i flag s = 0 := by
  have eq := headSlots b L neg e l i flag h
  obtain ⟨a,d⟩ := Prod.mk.inj eq
  simp only [readShort,a,d,Kernel.unpackAt,one_pow,Nat.zero_div,Nat.zero_mod]

open _root_.Alias29.Radix
def headRate (k e : ℕ) (i : Bool) (s : ℕ) :=
  let (X,Z) := Head.headPair e i
  ((Z / (X^29)^k) % X^29) / X^s % X

theorem headRateEq (e : ℕ) (he : e ≤ 28) (i : Bool) (s : ℕ) :
    readShort 8 0 k (28-e) false e 0 i i s = headRate k e i s := by
  have eq := (fastStoreEq 8 0 (28-e) false e 0 i i).trans (Head.both ⟨e,by omega⟩ i)
  have a : baseAt 8 0 (28-e) false e 0 i i = (Head.headPair e i).1 := congrArg Prod.fst eq
  have d : storage 8 0 (28-e) false e 0 i i = (Head.headPair e i).2 := congrArg Prod.snd eq
  simp only [readShort,headRate,a,d,Kernel.unpackAt,show 28-e+e+0+1=29 by omega]

theorem priceAtHead {b : Fin 11} (hb : 8 ≤ b.val) (e l : ℕ)
    (h : k+e+l ≤ 28) (i flag : Bool) (s : Fin 29) :
    library 28 b 0 k i e l flag s =
      if i=flag ∧ l=0 then headRate k e i s.val else 0 := by
  rw [packedLibraryEq 28 hb (by decide : 0<4)]
  simp only [packedLibrary,if_pos h,headSkip 8 k (28-(e+l)) true e l i flag (by simp),Nat.sub_zero]
  split
  · rename_i a
    obtain ⟨rfl,rfl⟩ := a
    rw [Nat.add_zero,headRateEq k e (by omega)]
  · rename_i a
    exact headSkip 8 k _ false e l i flag (by simpa using a) _

#print axioms priceAtHead
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

