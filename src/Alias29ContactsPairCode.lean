import Alias29ContactsPairCDF
import Alias29ContactsPairPanel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10800
section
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

variable (u b k : ℕ) (n : Bool → ℕ) (m : Mask) (v : Bool) (t : Quad) (R : ℕ)
def seat (i : Fin 4) (x : Bool) := if i∈m then
  ∏ o : Bool, booth u b (stencil b (fun _ => x)) .pending (some (side i)) v t R (some (i,o))
  else 1

theorem seatEq (ht : ∀ i, t i ≤ cap b+1) (i : Fin 4) (x : Bool) :
    (seat u b m v t R i x:ℚ) = (if i∈m then (16:ℚ)^2 else 1)*foldAt u b m v t R i x := by
  by_cases h : i∈m
  · simp only [seat,h,↓reduceIte,Nat.cast_prod,boothValue _ _ _ _ _ _ _ _ _ ht,foldAt,
      reservedAt,prod_mul_distrib,prod_const,card_univ,Fintype.card_bool]
  simp [seat,foldAt,h]

theorem seatSum (ht : ∀ i, t i ≤ cap b+1) :
    ((∏ i, ∑ x, seat u b m v t R i x:ℕ):ℚ) =
      (16:ℚ)^(2*m.card) * ∏ i, ∑ x, foldAt u b m v t R i x := by
  simp only [Nat.cast_prod,Nat.cast_sum,seatEq u b m v t R ht,←mul_sum]
  rw [prod_mul_distrib,←prod_filter,filter_mem_eq_inter,univ_inter,prod_const,pow_mul]

def fees := ∏ a, (n a).descFactorial (demand (hue (m:=m)) a)
def codeTerm := fees n m *
    (booth u b (fun _ => false) .centered none v t R none ^ k *
      ∏ a, booth u b (fun _ => false) .pending (some a) v t R none ^
        room (hue (m:=m)) n a) *
    ∏ i, ∑ x, seat u b m v t R i x

theorem demandSum : demand (hue (m:=m)) true + demand (hue (m:=m)) false = 2*m.card := by
  have eq : univ.filter (fun y : ↥m × Bool => ¬hue y=true) = univ.filter (fun y => hue y=false) := by
    ext y;simp
  unfold demand
  rw [←eq,card_filter_add_card_filter_not,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,mul_comm]

theorem slots (h : fees n m ≠ 0) :
    k + ∑ a, room (hue (m:=m)) n a + 2*m.card = populationSize k n := by
  have z (a : Bool) : demand (hue (m:=m)) a ≤ n a := by
    by_contra! h0
    exact h (prod_eq_zero (mem_univ a) (Nat.descFactorial_of_lt h0))
  rw [Fintype.sum_bool,←demandSum m]
  have := z false
  have := z true
  unfold room populationSize
  omega

theorem codeEq (ht : ∀ i, t i ≤ cap b+1) :
    (codeTerm u b k n m v t R:ℚ) = 16^populationSize k n * groupedPower u b k n m v t R := by
  by_cases e : fees n m = 0
  · unfold fees at e; simp only [codeTerm,groupedPower,fees,e,Nat.cast_zero,Nat.cast_mul,zero_mul,mul_zero]
  rw [codeTerm,Nat.cast_mul,seatSum _ _ _ _ _ _ ht,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_prod,groupedPower,←slots k n m e]
  simp only [Nat.cast_pow,boothValue _ _ _ _ _ _ _ _ _ ht,mul_pow,pow_add,solo,
    prod_mul_distrib,prod_pow_eq_pow_sum,fees]
  ring
#print axioms codeEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
