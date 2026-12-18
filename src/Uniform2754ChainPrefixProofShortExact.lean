import Uniform2754ChainPrefixProofShortManual
import Uniform2754ChainPrefixProofShortProject
import Alias29ContactsPairRankLiteEq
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

def costAt (d e : Masks.Mask) (neg : Bool) (s : Quad) : ℤ :=
  let sign := sideWeight neg (signProduct e (markSlot b.val s))
  if sign = 0 then 0 else
    (sign * ((if d 0 || d 1 || d 2 || d 3 then 1 else 4) *
      manual b c k p (clipped b c s) R d) : ℕ)

def wholeCost (d e : Masks.Mask) (neg : Bool) :=
  (_root_.Alias29.PairLite.totalCost b.val (fun x y z w =>
    costAt b c k p R d e neg ![x,y,z,w])).toNat

theorem manualPrice (d : Mask) (neg : Bool) (hb : 2≤b.val)
    (hm : ∀ j∈m, j.val ≤ c) :
    signedTerm b c u k p m R d neg =
    wholeCost b c k p R (masksEquiv m) (masksEquiv (fixedMask c d)) neg := by
  rw [wholeCost,RapidRank.totalLite]
  apply (Int.toNat_natCast _).symm.trans
  apply congrArg Int.toNat
  apply signedProject
  intro s h
  have w : (![s 0,s 1,s 2,s 3] : Quad) = s := by funext i;fin_cases i <;> rfl
  have h' (i) : clipped b c s i ≤ cap b.val+1 := by unfold clipped;split;exact h _;exact le_rfl
  have he : m.Nonempty ↔ (masksEquiv m 0 || masksEquiv m 1 || masksEquiv m 2 || masksEquiv m 3)=true := by
    simp [masksEquiv,Finset.Nonempty,Fin.exists_fin_succ,or_assoc]
  simp only [w,oneRank,costAt,signProductEq,manualShort b c u k p m _ R hb h' hm,he]
  by_cases h0 : sideWeight neg (signProduct (masksEquiv (fixedMask c d)) (markSlot b.val s)) = 0 <;> simp [h0]

#print axioms manualPrice
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
