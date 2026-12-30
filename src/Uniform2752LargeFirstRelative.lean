import Uniform2752LargeFirstJointPlan

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace UnionLaw
open Contacts Contacts.Masks PhysicalRanks
variable {L : Type} [Fintype L] [DecidableEq L] {h : ℕ}

def relative (s : L → Site) (x : Site) := fun l => s l - x

theorem center_zero (s : L → Site) (x : Site) :
    atCenter (relative s x) 0 = atCenter s x := by
  ext l
  simp only [atCenter,relative,mem_filter,sub_eq_zero]

theorem supply_zero (x y : Site) (u t : Column) (i : Fin 4) :
    supplies (realize (y-x) u) (realize 0 t) i = supplies (realize y u) (realize x t) i := by
  have eq := congrArg (fun D : Mask => i ∈ D) (translate x (y-x) u t)
  rw [show x + (y-x) = y by rw [add_comm,sub_add_cancel]] at eq
  simpa only [supply,mem_filter,mem_univ,true_and] using eq.symm

theorem columns_zero (s : L → Site) (x : Site) (g : Fin h → L) (t : Column) (a : L → Column) :
    goodColumns (relative s x) 0 g t a = goodColumns s x g t a := by
  unfold goodColumns
  rw [center_zero]
  have eq : (fun l => supplies (realize (relative s x l) (a l)) (realize 0 t)) =
      (fun l => supplies (realize (s l) (a l)) (realize x t)) :=
    funext fun l => funext fun i => supply_zero _ _ _ _ i
  rw [eq]

theorem bill_zero {V : Type} [Fintype V] (s : V → L → Site) (x : Site) (Y : V → ℚ) :
    cappedBill s x Y = cappedBill (fun v => relative (s v) x) 0 Y := by
  simp only [cappedBill,columnBill,columns_zero]

end UnionLaw
namespace UnionLaw
open Contacts PhysicalRanks
variable {R V L : Type} [Fintype R] [Fintype V] [Fintype L] [DecidableEq L]

theorem avg_pair (f : R × V → ℚ) :
    avg (fun r => avg (fun v => f (r,v))) = avg f := by
  unfold avg
  rw [← sum_div,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_comm,← div_div]

theorem bill_pair (s : R × V → L → Site) (Y : R × V → ℚ) :
    avg (fun r => columnBill (fun v => s (r,v)) 0 (fun v => Y (r,v))) = columnBill s 0 Y := by
  have shift {A : Type} [Fintype A] (p : R → A → ℚ) :
      avg (fun r => avg (p r)) = avg (fun a => avg (fun r => p r a)) := by
    unfold avg
    rw [← sum_div,sum_comm,div_right_comm,sum_div]
  unfold columnBill
  rw [shift]
  apply congrArg avg
  funext t
  rw [avg_label]
  refine sum_congr rfl fun n _ => ?_
  have scale (f : R → ℚ) (x : ℚ) : avg (fun r => f r / x) = avg f / x := by
    unfold avg
    rw [← sum_div,div_right_comm]
  rw [scale,avg_label]
  refine congrArg (· / (n.val.factorial : ℚ)) (sum_congr rfl fun g _ => ?_)
  exact avg_pair (fun z => avg fun a => if goodColumns (s z) 0 g t a then Y z else 0)

theorem pool_target (s : V → L → Site) (x : R → Site) (Y : R → V → ℚ) :
    avg (fun r => cappedBill s (x r) (Y r)) ≤
      cappedBill (fun z : R × V => relative (s z.2) (x z.1)) 0 (fun z => Y z.1 z.2) := by
  unfold cappedBill
  refine le_min ?_ ?_
  · rw [← avg_pair]
    exact Refresh.avg_order fun r => min_le_left _ _
  rw [← bill_pair]
  refine Refresh.avg_order fun r => ?_
  simp only [columnBill,columns_zero]
  exact min_le_right _ _

end UnionLaw
namespace Tariff
open Contacts PhysicalRanks Paths Batch Donor UnionLaw Refresh
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

abbrev Trial (k : Fin 3) (q : ℕ) := Ticket × (Fin q → Tape45 (Event.width k))

def relSites (k : Fin 3) (z : Trial k q) :=
  relative (finalSites k z.2) ((Event.path k z.1).site 44)

def trialMass (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (z : Trial k q) :=
  massAll P k j b t z.1 S K T z.2

theorem mean_le_trial (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) :
    meanBill P k j b t S K T ≤
      cappedBill (relSites k) 0 (trialMass P k j b t S K T) * ((Event.width k ^ q : ℕ) : ℚ) := by
  have dist {A : Type} [Fintype A] (f : A → ℚ) (x : ℚ) :
      avg (fun a => f a * x) = avg f * x := by
    unfold avg
    rw [← sum_mul,div_mul_eq_mul_div]
  unfold meanBill
  rw [dist (fun r => ∑ M, meanPlan P k j b t r M S K T)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact le_trans (avg_order fun r => joint_all P k j b t r S K T)
    (pool_target (finalSites k) (fun r => (Event.path k r).site 44)
      (fun r => massAll P k j b t r S K T))

end Tariff
#print axioms UnionLaw.columns_zero
#print axioms UnionLaw.pool_target
#print axioms Tariff.mean_le_trial
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
