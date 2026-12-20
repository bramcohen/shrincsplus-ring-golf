import Uniform2754CarrierFourthScatter

/-! Group rational bounds for individual paths and menus into the
same triangular sum as the kernel-checked day-20 row. -/
namespace Uniform2754.CarrierDerivative.FourthMenu
open Finset CarrierRawMenu
noncomputable section
set_option maxHeartbeats 1800000

def totalCharge (V y : ℕ) (f : ℕ → ℕ → ℚ) :=
  ∑ v ∈ range (V+1), ∑ x ∈ range (V-v+1), f v x * factor v x y

theorem gather {α : Type*} (xs : List α) (V y : ℕ) (p : α → ℚ)
    (f : α → ℕ → ℕ → ℚ) (ok : ∀ a ∈ xs, p a * 2^144 ≤ totalCharge V y (f a)) :
    (xs.map p).sum * 2^144 ≤ totalCharge V y (fun v x => (xs.map fun a => f a v x).sum) := by
  induction xs with
  | nil => simp [totalCharge]
  | cons a xs ih =>
    have le := add_le_add (ok a (by simp)) (ih (fun b hb => ok b (by simp [hb])))
    simpa only [totalCharge,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] using le

def pathCost (r : FourthMenu) (L : ℕ) (ws : List ℕ) (v x : ℕ) :=
  if v+x ≤ r.demand then Ranked.selectPath (v+r.menu.input.e)
    r.menu.input.e (r.lanes L v x) ws else 0

def menuCost (L : ℕ) (r : FourthMenu) (v x : ℕ) :=
  if v+x ≤ r.demand then r.fee L v x 0 else 0

theorem collect_paths (r : FourthMenu) (L v x : ℕ) (len : r.menu.input.fs.length ≤ 4) :
    ((paths r.menu.input.fs r.a).map fun ws => pathCost r L ws v x).sum =
      menuCost L r v x := by
  by_cases hit : v+x ≤ r.demand
  · simp only [pathCost,menuCost,hit,if_true,fee_paths r L v x len]
  · simp [pathCost,menuCost,hit]

theorem collect_menus (rs : List FourthMenu) (L v x : ℕ) :
    (rs.map fun r => menuCost L r v x).sum = cost L v x rs := by
  induction rs with
  | nil => simp [cost,active]
  | cons r rs ih =>
    unfold cost active at ih ⊢
    by_cases hit : v+x ≤ r.demand <;> simp [menuCost,hit,← ih]

#print axioms gather
end
end Uniform2754.CarrierDerivative.FourthMenu
