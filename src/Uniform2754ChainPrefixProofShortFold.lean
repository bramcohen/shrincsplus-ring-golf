import Uniform2754ChainPrefixProofUnsigned
import Uniform2754ChainRepairGapClipSingle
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
def item (i : Fin 4) (x : Bool) :=
  if i∈m then ∏ o : Bool,
    shortBooth b c u (stencil b.val (fun _ => x)) (some (i,o)) .pending (some (side i)) t R
  else 1

theorem sites (x : Bits 4) :
    (∏ y : ↥m × Bool, shortBooth b c u (stencil b.val x) (some (y.1.val,y.2))
      .pending (some (Paired.hue y)) t R) = ∏ i, item b c u m t R i (x i) := by
  rw [Fintype.prod_prod_type]
  unfold item
  rw [←prod_filter,filter_mem_eq_inter,univ_inter,prod_subtype m (fun j => Iff.rfl)]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro o _
  simp only [shortBooth,offers,stencil,Paired.hue]

def groupedTerm :=
  fees p m *
    (shortBooth b c u (fun _ => false) none .centered none t R ^ k *
    (∏ a, shortBooth b c u (fun _ => false) none .pending (some a) t R ^
      room (Paired.hue (m:=m)) p a)) *
    ∏ i, ∑ d, item b c u m t R i d

theorem foldFour : (∑ z : Bits 4, shortTerm b c u k p m (stencil b.val z) t R) =
    groupedTerm b c u k p m t R := by
  rw [groupedTerm,Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [shortTerm,sites,← mul_assoc]
  rfl

def signedTerm (d : Mask) (neg : Bool) :=
  ∑ a : Fin (radix b.val), ∑ x : Masks.Mask,
    sideWeight neg (orientInt (fixedMask c d) x) * ((if m.Nonempty then 1 else 4) *
      groupedTerm b c u k p m (testShort b c a x) R)

theorem unfoldSide (i flag neg : Bool) :
    unsigned b c u k i p flag neg R =
    ∑ d : Mask, if byFlag i d = flag ∧ fits c d then
      signedTerm b c u k p (needMask i d) R d neg else 0 := by
  unfold unsigned
  apply sum_congr rfl
  intro d _
  split
  · rw [signedTerm,sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [←mul_sum,←mul_sum,foldFour]
  rfl

#print axioms unfoldSide
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
