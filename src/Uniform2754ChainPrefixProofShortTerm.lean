import Uniform2754ChainPrefixProofShortCount
import Alias29ContactsPairCode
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
def shortTerm (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask)
    (f : Bits 4) (t : Quad) (R : ℕ) :=
  fees p m *
    (shortBooth b c u f none .centered none t R ^ k *
     (∏ a, shortBooth b c u f none .pending (some a) t R ^ room (Paired.hue (m:=m)) p a) *
     ∏ y : ↥m × Bool, shortBooth b c u f (some (y.1.val,y.2)) .pending (some (Paired.hue y)) t R)

def testShort (b : Fin 11) (c : ℕ) (a : Fin (radix b.val)) (x : Masks.Mask) :=
  testRank b.val a (fun i => decide (i.val ≤ c) && x i)

theorem shortTermEq (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask)
    (f : Bits 4) (a : Fin (radix b.val)) (x : Masks.Mask) (R : ℕ) :
    tallyProduct u b.val 0 k p m f c (fun r => stripAt b c r a x * singleStay r R) =
      (shortTerm b c u k p m f (testShort b c a x) R : ℚ) /
        (16 * radix b.val : ℚ)^populationSize k p := by
  by_cases h : fees p m = 0
  · rw [shortTerm,h,tallyProduct]
    unfold fees at h
    rw [h];simp
  rw [← slots k p m h]
  simp only [tallyProduct,stripeProduct,Nat.zero_sub,pow_zero,mul_one,shortBoothEq,
    shortTerm,testShort,div_pow,prod_div_distrib,prod_pow_eq_pow_sum,prod_const,
    card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,fees,Nat.cast_mul,
    Nat.cast_prod,Nat.cast_pow,pow_add]
  rw [Nat.mul_comm m.card 2]
  simp only [div_eq_mul_inv,mul_inv]
  ring

#print axioms shortTermEq
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
