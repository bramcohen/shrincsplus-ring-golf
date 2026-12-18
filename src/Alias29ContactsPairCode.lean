import Alias29ContactsPairCDF
import Alias29ContactsPairFold
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10800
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
