import HeavyGuardTerminal2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower
open Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks

def fixed (x : Site) (c : ℕ) {n : ℕ} (d : Fin n → ↥shifts) :=
  ∑ y : Column, ∑ u : Fin c → Column, ∑ v : Fin n → Column,
    if Guard (endpoints x (u,fun i => (d i,v i))) (realize x y) then 1 else 0

theorem fixed_sum (x : Site) (c n : ℕ) :
    ∑ d : Fin n → ↥shifts, fixed x c d = allCounts c n := by
  rw [all_eq x,show (∑ d : Fin n → ↥shifts, fixed x c d) =
      ∑ y : Column, ∑ d : Fin n → ↥shifts, ∑ u : Fin c → Column, ∑ v : Fin n → Column,
        if Guard (endpoints x (u,fun i => (d i,v i))) (realize x y) then 1 else 0 from
    sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm,card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  let e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ↥shifts) (fun _ => Column)).symm
  rw [← Equiv.sum_comp e (fun w => if Guard (endpoints x (u,w)) (realize x y)
      then (1 : ℕ) else 0),Fintype.sum_prod_type]

def fixedRate (x : Site) (K : ℚ) (c r : ℕ) {n : ℕ} (d : Fin n → ↥shifts) :=
  K * (fixed x c d : ℚ) / 1020^(1+c+n) * ((r:ℚ)/2048)^n

theorem fixedRate_sum (x : Site) (K : ℚ) (c r n : ℕ) :
    (∑ d : Fin n → ↥shifts, fixedRate x K c r d) / (n.factorial : ℚ) =
      K * amount c r n := by
  unfold fixedRate amount
  rw [← sum_mul,← sum_div,← mul_sum,← Nat.cast_sum,fixed_sum]
  rw [div_mul_eq_div_div]
  ring

#print axioms fixed_sum
#print axioms fixedRate_sum
end GuardPower
end
end Uniform2752.Heavy.Middle
