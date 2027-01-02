import Uniform2752LargeFirstGuardOffsets

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace UnionLaw
open Contacts PhysicalRanks Refresh
variable {L V : Type} [Fintype L] [DecidableEq L] [Fintype V] {h : ℕ}

def positionMass (s : V → L → Site) (x : Site) (d : Fin h → Shift) (Y : V → ℚ) :=
  ∑ g : Fin h → L, avg (fun v => if positioned (s v) x g d then Y v else 0)

theorem guarded_mass (s : V → L → Site) (x : Site) (c h : ℕ) (Y : V → ℚ) :
    (∑ g : Fin h → L, avg (fun v => shiftCost (s v) x g c * Y v)) =
      ∑ d : Fin h → Shift, offsetCost x c d * positionMass s x d Y := by
  unfold positionMass shiftCost avg
  simp only [sum_mul,ite_mul,zero_mul]
  have at_g (g : Fin h → L) :
      (∑ v, ∑ d : Fin h → Shift, if positioned (s v) x g d then offsetCost x c d * Y v else 0) /
        (Fintype.card V : ℚ) =
      ∑ d : Fin h → Shift, offsetCost x c d *
        ((∑ v, if positioned (s v) x g d then Y v else 0) / (Fintype.card V : ℚ)) := by
    rw [sum_comm,sum_div]
    simp only [← mul_div_assoc,mul_sum,mul_ite,mul_zero]
  simp only [at_g]
  rw [sum_comm]
  simp only [mul_sum]

theorem offset_charge (s : V → L → Site) (x : Site) (c h : ℕ) (Y : V → ℚ)
    (hy : ∀ v, 0 ≤ Y v) (active : ∀ v, Y v ≠ 0 → (atCenter (s v) x).card = c)
    (cap : ℚ) (paid : ∀ d : Fin h → Shift, positionMass s x d Y ≤ cap) :
    (∑ g : Fin h → L, avg (fun v => avg (fun t => avg (fun a =>
      if goodColumns (s v) x g t a then Y v else 0)))) ≤
      (guardCounts c h : ℚ) / 1020^(1+c+h) * cap := by
  refine le_trans (b := ∑ g : Fin h → L, avg (fun v => shiftCost (s v) x g c * Y v)) ?_ ?_
  · refine sum_le_sum fun g _ => avg_order fun v => ?_
    by_cases e : Y v = 0
    · simp [e,avg]
    exact shiftCost_bound _ _ _ (active v e) _ (hy v)
  rw [guarded_mass,← cost_total x,sum_mul]
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (paid d) (offsetCost_nonneg _ _ _)

end UnionLaw
namespace UnionLaw
open Contacts PhysicalRanks Refresh
variable {L V : Type} [Fintype L] [DecidableEq L] [Fintype V]

theorem regroup {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    (F : X → I → Y → ℚ) (d : ℚ) :
    avg (fun x => (∑ i, avg (F x i)) / d) =
      (∑ i, avg (fun y => avg (fun x => F x i y))) / d := by
  unfold avg
  rw [← sum_div,div_right_comm]
  apply congrArg (· / d)
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_div,div_right_comm,sum_comm,sum_div]

def columnBill (s : V → L → Site) (x : Site) (Y : V → ℚ) :=
  avg (fun t => ∑ n : Fin 5, (∑ g : Fin n.val → L, avg (fun v => avg (fun a =>
    if goodColumns (s v) x g t a then Y v else 0))) / (n.val.factorial : ℚ))

theorem capped_price (s : V → L → Site) (x : Site) (c r : ℕ) (Y : V → ℚ)
    (hy : ∀ v, 0 ≤ Y v) (active : ∀ v, Y v ≠ 0 → (atCenter (s v) x).card = c)
    (K : ℚ) (hk : 0 ≤ K) (base : avg Y ≤ K)
    (paid : ∀ n : Fin 5, ∀ d : Fin n.val → Shift,
      positionMass s x d Y ≤ ((r : ℚ) / 2048)^n.val * K) :
    min (avg Y) (columnBill s x Y) ≤ guardPrice guardCounts c r * K := by
  unfold guardPrice
  have dist (a b : ℚ) : min a b * K = min (a*K) (b*K) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_right h hk)]
    rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_right h hk)]
  rw [dist,one_mul]
  refine min_le_min base ?_
  unfold columnBill
  rw [avg_label,sum_mul]
  refine sum_le_sum fun n _ => ?_
  rw [regroup (fun t (g : Fin n.val → L) v => avg (fun a =>
    if goodColumns (s v) x g t a then Y v else 0))]
  refine (div_le_div_of_nonneg_right (offset_charge s x c n.val Y hy active _ (paid n))
    (by positivity : (0 : ℚ) ≤ n.val.factorial)).trans_eq ?_
  unfold guardTerm
  rw [← div_div]
  ring

end UnionLaw
#print axioms UnionLaw.guarded_mass
#print axioms UnionLaw.offset_charge
#print axioms UnionLaw.capped_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
