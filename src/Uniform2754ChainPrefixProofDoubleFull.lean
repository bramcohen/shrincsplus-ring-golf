import Uniform2754ChainPrefixProofDoubleCheck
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






open _root_.Alias29.Radix
variable (e l : ℕ) (i flag : Bool)

def secondRate (s : ℕ) :=
  let (X,Z) := Double.pairAt e i flag neg
  ((Z / (X^29)^k) % X^29) / X^s % X

theorem secondRateEq (h : e+l ≤ 28) (s : ℕ) :
    readShort 8 1 k (28-(e+l)) neg e l i flag s =
    if l=0 then secondRate k neg e i flag s else 0 := by
  have eq := fastStoreEq 8 1 (28-(e+l)) neg e l i flag
  split
  · rename_i a
    subst l
    rw [Nat.add_zero] at eq ⊢
    have chk := eq.trans (Double.checked ⟨e,by omega⟩ i flag neg)
    have a : baseAt 8 1 (28-e) neg e 0 i flag = (Double.pairAt e i flag neg).1 := congrArg Prod.fst chk
    have d : storage 8 1 (28-e) neg e 0 i flag = (Double.pairAt e i flag neg).2 := congrArg Prod.snd chk
    simp only [readShort,secondRate,a,d,Kernel.unpackAt,show 28-e+e+0+1=29 by omega]
  rename_i hl
  have z := secondSkip 8 (fun j => if j then l else e)
  have z' (R T L : ℕ) := z R T L neg i flag hl
  simp only [fastBase,fastStorage,z',zero_add] at eq
  obtain ⟨a,d⟩ := Prod.mk.inj eq
  simp only [readShort,a,d,Kernel.unpackAt,one_pow,Nat.zero_div,Nat.zero_mod]

theorem priceAtSecond {b : Fin 11} (hb : 8 ≤ b.val) (h : k+e+l ≤ 28) (s : Fin 29) :
    library 28 b 1 k i e l flag s =
      if l=0 then secondRate k false e i flag s.val - secondRate k true e i flag s.val else 0 := by
  rw [packedLibraryEq 28 hb (by decide : 1<4)]
  simp only [packedLibrary,if_pos h,secondRateEq k false e l i flag (by omega),
    secondRateEq k true e l i flag (by omega)]
  split <;> simp

#print axioms priceAtSecond
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

