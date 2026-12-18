import Alias29ContactsPairPanel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800
variable (u b k : ℕ) (n : Bool → ℕ) (m : Mask) (v : Bool) (d : Mask) (t : Quad) (X : ℚ)

def reservedAt (i : Fin 4) (x : Bool) :=
  ∏ o : Bool, single u b (stencil b (fun _ => x)) (some (i,o)) .pending (some (side i)) v t X

def foldAt (i : Fin 4) (x : Bool) :=
  if i∈m then reservedAt u b v t X i x else 1

theorem oneSite (x : Bits 4) :
    (∏ y : ↥m × Bool, single u b (stencil b x) (some (y.1.val,y.2))
      .pending (some (hue y)) v t X) = ∏ i, foldAt u b m v t X i (x i) := by
  rw [Fintype.prod_prod_type]
  unfold foldAt
  rw [←prod_filter,filter_mem_eq_inter,univ_inter,prod_subtype m (fun j => Iff.rfl)]
  apply prod_congr rfl
  intro i _
  unfold reservedAt
  apply prod_congr rfl
  intro o _
  rw [singleList,singleList]
  simp only [offers,stencil,hue]

def solo (l : Option Bool) (g : Status) := single u b (fun _ => false) none g l v t X

def groupedPower :=
  ((∏ a, (n a).descFactorial (demand (hue (m:=m)) a):ℕ):ℚ) *
  (solo u b v t X none .centered ^ k *
   (∏ a, solo u b v t X (some a) .pending ^ room (hue (m:=m)) n a)) *
   ∏ i, ∑ e, foldAt u b m v t X i e

theorem totalSites : (∑ x : Bits 4, tallyProduct u b (populationSize k n) k n m (stencil b x) v t X) =
    groupedPower u b k n m v t X := by
  have z : populationSize k n-n false-n true-k=0 := by unfold populationSize;omega
  rw [groupedPower,Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [tallyProduct,stripeProduct,oneSite,z,pow_zero,mul_one,←mul_assoc]
  rfl

theorem panelFold (R : ℕ) : panelPower u b k n m v d R = (16:ℚ)^populationSize k n *
    ∑ y : Fin (radix b), ∑ a : Masks.Mask, orientation d a *
      groupedPower u b k n m v (testRank b y a) R := by
  unfold panelPower matrixPower
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [←mul_sum,totalSites]
#print axioms panelFold
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
