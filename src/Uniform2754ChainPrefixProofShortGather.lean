import Uniform2754ChainPrefixProofShortBits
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
def colSum (m d : Masks.Mask) (s : Quad) :=
  let y := costAt b c 0 p R m d neg s
  if y=0 then 0 else y * (PairLite.series (T*cutCenter b c (clipped b c s) R) L:ℤ)

theorem colEq (m d : Masks.Mask) (s : Quad) :
    (∑ k ∈ range (L+1), costAt b c k p R m d neg s * (T:ℤ)^k) =
    colSum b c p R T L neg m d s := by
  have h (k : ℕ) : costAt b c k p R m d neg s =
      costAt b c 0 p R m d neg s * (cutCenter b c (clipped b c s) R:ℤ)^k := by
    unfold costAt
    dsimp only
    split
    · simp
    simp only [manual,pow_zero,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
    ring
  conv_lhs => arg 2; ext k; rw [h k]
  rw [colSum]
  split
  · rename_i e;simp [e]
  rw [seriesEq,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Nat.cast_pow,Nat.cast_mul,mul_pow]
  ring

def jointWord (m d : Masks.Mask) :=
  (PairLite.totalCost b.val (fun x y z w => colSum b c p R T L neg m d ![x,y,z,w])).toNat

theorem jointWordEq (hb : 2≤b.val) (hm : ∀ j∈m, j.val≤c) :
    (∑ k ∈ range (L+1), signedTerm b c u k p m R d neg * T^k) =
      jointWord b c p R T L neg (masksEquiv m) (masksEquiv (fixedMask c d)) := by
  rw [jointWord,totalLite]
  apply (Int.toNat_natCast _).symm.trans
  apply congrArg Int.toNat
  simp only [signedTerm,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,sum_mul]
  rw [sum_comm]
  conv_lhs => arg 2;ext a;rw [sum_comm]
  let F := fun (s : Quad) (x : Masks.Mask) =>
    ∑ k ∈ range (L+1), oneRank b c u k p m R d neg s x * (T:ℤ)^k
  trans ∑ a : Fin (radix b.val), ∑ x : Masks.Mask, F (testRank b.val a x) x
  · simp only [F,oneRank,clippedTest,Nat.cast_mul]
  apply projectBounded
  intro s h
  have w : (![s 0,s 1,s 2,s 3] : Quad) = s := by funext i;fin_cases i <;> rfl
  have h' (i) : clipped b c s i ≤ cap b.val+1 := by unfold clipped;split;exact h _;exact le_rfl
  have he : m.Nonempty ↔ (masksEquiv m 0 || masksEquiv m 1 || masksEquiv m 2 || masksEquiv m 3)=true := by
    simp [masksEquiv,Finset.Nonempty,Fin.exists_fin_succ,or_assoc]
  rw [w,←colEq]
  apply sum_congr rfl
  intro k _
  simp only [oneRank,costAt,signProductEq,manualShort b c u k p m _ R hb h' hm,he]
  by_cases h0 : sideWeight neg (signProduct (masksEquiv (fixedMask c d)) (markSlot b.val s)) = 0 <;> simp [h0]

#print axioms jointWordEq
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
