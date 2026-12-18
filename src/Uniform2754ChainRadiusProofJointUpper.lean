import Uniform2754ChainRadiusProofJointOrder
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint

def upperCold (b x Y Z : ℕ) (f : Flags) : Code → ℕ :=
  let y := min Y (b-x-(f 4).toNat-(f 5).toNat)
  let z := min Z (b-x-y)
  LatePair.decode b x y z f

theorem liftCold (b x Y Z y z : ℕ) (f : Flags)
    (cap : x+y+z ≤ b) (a : y ≤ Y) (c : z ≤ Z)
    (my : (f 2).toNat+(f 3).toNat ≤ y) (mz : (f 4).toNat+(f 5).toNat ≤ z) :
    grows (polyCold (LatePair.decode b x y z f)) (polyCold (upperCold b x Y Z f)) := by
  rw [polyOrdinary,polyOrdinary]
  refine growsMul ?_ (growsRefl _)
  apply ordinary <;> simp only [upperCold,LatePair.decode] <;> omega

def upperProfile (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) (f : Flags) :=
  upperCold (n-w.k-E-L) w.x w.y (if d.val ≤ 1 then w.z else 0) f

theorem liftPossible {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (decode : LatePair.decode (n-w.k-E-L) w.x
      (tierSize freq 2) (tierSize freq 3) (flags freq) = freq) :
    grows (polyCold freq) (polyCold (upperProfile n d w E L (flags freq))) := by
  obtain ⟨a,b,c,e⟩ := sizes freq
  have total := P.count
  have age := P.hot
  have bound : w.x + tierSize freq 2 + tierSize freq 3 ≤ n-w.k-E-L := by omega
  have small : (flags freq 2).toNat + (flags freq 3).toNat ≤ tierSize freq 2 := by
    have p := congrFun decode (4,0,4,0)
    have q := congrFun decode (8,0,8,0)
    simp only [LatePair.decode] at p q
    omega
  have big : (flags freq 4).toNat + (flags freq 5).toNat ≤ tierSize freq 3 := by
    have p := congrFun decode (1,0,4,0)
    have q := congrFun decode (1,0,8,0)
    simp only [LatePair.decode] at p q
    omega
  have cmp := liftCold _ _ _ _ _ _ (flags freq) bound P.warm P.cold small big
  rw [decode] at cmp
  exact cmp

#print axioms liftPossible
end Joint

namespace Joint

theorem coldCeiling (b A : ℕ) (freq target : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28)
    (Y : ℕ → ℕ → Channel) (S R : ℕ) (s : 0 < S) (r : 0 < R)
    (w : ℕ → ℕ) (safe : (∑ i ∈ range (29*b+1), w i)*2^128 ≤ R)
    (pay : ∀ i ∈ range (29*b+1),
      coldWeights b A (hotGroups target) (quietGroups target) Y i * S ≤ (w i:ℚ))
    (mono : grows (polyCold freq) (polyCold target))
    (hot : hotGroups freq = hotGroups target)
    (quiet : quietGroups freq = quietGroups target)
    (fit : jointPack 29 1 ((coldGroups target).map (setLane 1)) < 2^128) :
    lookup b A freq Y ≤ (readPrice b w target R : ℚ) / S := by
  rw [le_div_iff₀ (by positivity : (0:ℚ)<S),coldEq b A freq n Y,coldLinear,
    hot,quiet,readPrice,sum_mul]
  have ok : (∑ i ∈ range (29*b+1),w i) * (polyCold target).eval 1 < R := by
    rw [polyCold,jointEval]
    rcases Nat.eq_zero_or_pos (∑ i ∈ range (29*b+1),w i) with h|h
    · simp [h,r]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left fit h) safe
  have eq := packedDot _ _ _ _ ok
  rw [polyCold,jointEval] at eq
  rw [←eq,Nat.cast_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_assoc,Nat.cast_mul,mul_comm (w i:ℚ)]
  exact (mul_le_mul_of_nonneg_left (pay i hi) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (growsCoeff mono i)) (by positivity))

#print axioms coldCeiling
end Joint

namespace Joint

theorem upperBound {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (hn : n ≤ 28)
    (decode : LatePair.decode (n-w.k-E-L) w.x
      (tierSize freq 2) (tierSize freq 3) (flags freq) = freq)
    (Y : ℕ → ℕ → Channel) (S R : ℕ) (s : 0 < S) (r : 0 < R)
    (W : ℕ → ℕ) (safe : (∑ i ∈ range (29*(n-w.k-E-L)+1), W i)*2^128 ≤ R)
    (pay : ∀ i ∈ range (29*(n-w.k-E-L)+1),
      coldWeights (n-w.k-E-L) w.x
        (hotGroups (upperProfile n d w E L (flags freq)))
        (quietGroups (upperProfile n d w E L (flags freq))) Y i * S ≤ (W i:ℚ))
    (fit : jointPack 29 1 ((coldGroups (upperProfile n d w E L (flags freq))).map (setLane 1)) < 2^128) :
    lookup (n-w.k-E-L) w.x freq Y ≤ (readPrice (n-w.k-E-L) W
      (upperProfile n d w E L (flags freq)) R : ℚ) / S := by
  have low : mass freq (fun _ => 1) ≤ 28 := by have := P.count;omega
  apply coldCeiling _ _ _ _ low Y S R s r W safe pay (liftPossible P decode) _ _ fit
  · exact (congrArg hotGroups decode).symm.trans (by rfl)
  exact (congrArg quietGroups decode).symm.trans (by rfl)

#print axioms upperBound
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
