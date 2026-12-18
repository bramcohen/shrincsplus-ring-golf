import Uniform2754ChainPrefixProofTermDegree
import Uniform2754ChainPrefixProofEndCharge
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


open PackedTo

def sideWeight (neg : Bool) (a : ℤ) := if neg then (-a).toNat else a.toNat

def unsigned (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ)
    (flag neg : Bool) (R : ℕ) : ℕ :=
  ∑ d : Mask, if byFlag i d = flag ∧ fits c d then
    ∑ z : Bits 4, ∑ a : Fin (radix b.val), ∑ x : Masks.Mask,
      sideWeight neg (orientInt (fixedMask c d) x) *
      ((if (needMask i d).Nonempty then 1 else 4) *
        shortTerm b c u k p (needMask i d) (stencil b.val z) (testShort b c a x) R)
    else 0

theorem unsignedDiff (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ)
    (flag : Bool) (R : ℕ) :
    panelPartial b c u k i p flag R =
    (unsigned b c u k i p flag false R:ℤ) - unsigned b c u k i p flag true R := by
  have h (a : ℤ) : a = (sideWeight false a:ℤ) - sideWeight true a := by
    simp only [sideWeight,Bool.false_eq_true,↓reduceIte];omega
  simp only [panelPartial,unsigned,codePartial,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
    Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,←sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  split
  · simp only [←sum_sub_distrib,←sub_mul,←h]
  simp

theorem unsignedDegree (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ)
    (flag neg : Bool) :
    PackedTo (populationSize k p) (unsigned b c u k i p flag neg) := by
  unfold unsigned
  apply addUp
  intro d
  by_cases he : byFlag i d = flag ∧ fits c d
  · simp only [he,↓reduceIte]
    apply addUp
    intro z
    apply addUp
    intro a
    apply addUp
    intro x
    have h := shortDegreeBound b c u k p (needMask i d) (stencil b.val z) (testShort b c a x)
    simpa only [zero_add] using
      (PackedTo.const (sideWeight neg (orientInt (fixedMask c d) x)) 0).mul
        ((PackedTo.const (if (needMask i d).Nonempty then 1 else 4) 0).mul h)
  simp only [he,↓reduceIte]
  exact PackedTo.const _ _

#print axioms unsignedDegree
#print axioms unsignedDiff
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
