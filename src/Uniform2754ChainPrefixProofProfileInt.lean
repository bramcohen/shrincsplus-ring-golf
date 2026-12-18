import Uniform2754ChainPrefixProofShortTerm
import Uniform2754ChainPrefixProofSplitPrice
import Uniform2754ChainPrefixProofPanelAvg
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


def codePartial (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (d m : Mask) (R : ℕ) : ℤ :=
  ∑ z : Bits 4, ∑ a : Fin (radix b.val), ∑ x : Masks.Mask,
    orientInt (fixedMask c d) x *
      ((if m.Nonempty then 1 else 4 : ℤ) *
        shortTerm b c u k p m (stencil b.val z) (testShort b c a x) R)

theorem profileInt (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (d m : Mask) (R : ℕ) :
    profile b c u k d m R p =
    (codePartial b c u k p d m R:ℚ) / denominator b.val (populationSize k p) := by
  simp only [profile,atPoint,avg,Fintype.card_fin,show Fintype.card (Bits 4)=16 by simp [Bits],
    shortTermEq,codePartial,Int.cast_sum,Int.cast_mul,Int.cast_natCast,intEq,sum_div,
    denominator,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro x _
  by_cases h : m.Nonempty <;> simp only [discount,h,↓reduceIte,Int.cast_one,Int.cast_ofNat,
    div_eq_mul_inv,mul_inv] <;> ring

def panelPartial (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ) (flag : Bool)
    (R : ℕ) : ℤ :=
  ∑ d : Mask, if byFlag i d = flag ∧ fits c d then
    codePartial b c u k p d (needMask i d) R else 0

theorem panelPartialEq (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ) (flag : Bool)
    (R : ℕ) :
    splitFactors b c u k i p flag R =
    (panelPartial b c u k i p flag R:ℚ) / denominator b.val (populationSize k p) := by
  rw [splitFactors,panelPartial,Int.cast_sum,sum_div]
  apply sum_congr rfl
  intro d _
  by_cases h : byFlag i d = flag <;> by_cases ht : fits c d <;>
    simp [h,ht,Masks.ind,profileInt]

#print axioms panelPartialEq
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
