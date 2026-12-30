import Uniform2752LargeFirstMeanPlan
import Mathlib.Data.Fintype.Sum
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
variable {I J L X : Type}

def refill (g : I → L) (a : L → X) (v : I → X) : L → X :=
  fun l => @dite X (∃ i, g i = l) (Classical.propDecidable _) (fun h => v h.choose) (fun _ => a l)

theorem reread (g : I → L) (inj : Function.Injective g) (a : L → X) (v : I → X) :
    refill g a v ∘ g = v := by
  funext i
  have h : ∃ j, g j = g i := ⟨i,rfl⟩
  rw [Function.comp_apply,refill,dif_pos h,inj h.choose_spec]

theorem project_avg [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    [Fintype X] [Nonempty X] (g : I → L) (inj : Function.Injective g) (F : (I → X) → ℚ) :
    avg (fun a : L → X => F (a ∘ g)) = avg F := by
  let s : (L → X) × (I → X) → (L → X) × (I → X) :=
    fun z => (refill g z.1 z.2,z.1 ∘ g)
  have inv : Function.Involutive s := by
    rintro ⟨a,v⟩
    apply Prod.ext
    · funext l
      change refill g (refill g a v) (a ∘ g) l = a l
      unfold refill
      let : Decidable (∃ i, g i = l) := Classical.propDecidable _
      split
      · next h => exact congrArg a h.choose_spec
      · rfl
    exact reread g inj a v
  rw [swap_average s inv]
  simp only [s,reread g inj]
  exact fixed_column _

def halves : (I ⊕ J → X) ≃ (I → X) × (J → X) where
  toFun a := (a ∘ Sum.inl,a ∘ Sum.inr)
  invFun u := Sum.elim u.1 u.2
  left_inv a := by funext i; cases i <;> rfl
  right_inv _ := rfl

theorem two_groups [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] [Fintype X] [Nonempty X]
    (u : I → L) (v : J → L) (inj : Function.Injective (Sum.elim u v))
    (F : (I → X) → (J → X) → ℚ) :
    avg (fun a : L → X => F (a ∘ u) (a ∘ v)) =
      avg (fun b => avg (F b)) := by
  refine Eq.trans (project_avg _ inj (fun a => F (a ∘ Sum.inl) (a ∘ Sum.inr))) ?_
  unfold avg
  let e : (I ⊕ J → X) ≃ (I → X) × (J → X) := halves
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type,Fintype.card_congr e,
    Fintype.card_prod,Nat.cast_mul,mul_comm,← div_div,sum_div]
  rfl

end Refresh
namespace UnionLaw
open Contacts PhysicalRanks

abbrev Shift := ↥Witness.offsets

def offsetCost (x : Site) (c : ℕ) {h : ℕ} (d : Fin h → Shift) : ℚ :=
  avg fun t : Column => avg fun u : Fin c → Column => avg fun v : Fin h → Column =>
    if Guard (drawn x u (fun j => (d j,v j))) (realize x t) then (1 : ℚ) else 0

theorem offsetCost_nonneg (x : Site) (c : ℕ) {h : ℕ} (d : Fin h → Shift) :
    0 ≤ offsetCost x c d := by
  unfold offsetCost avg
  repeat' first | apply div_nonneg _ (by positivity) | apply sum_nonneg; intro _ _
  split <;> norm_num

def unpair (h : ℕ) : (Fin h → Outside) ≃ (Fin h → Shift) × (Fin h → Column) where
  toFun a := (fun i => (a i).1,fun i => (a i).2)
  invFun p i := (p.1 i,p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem cost_total (x : Site) (c h : ℕ) :
    (∑ d : Fin h → Shift, offsetCost x c d) =
      (guardCounts c h : ℚ) / 1020^(1+c+h) := by
  let f := fun (t : Column) (u : Fin c → Column) (v : Fin h → Outside) =>
    if Guard (drawn x u v) (realize x t) then (1 : ℚ) else 0
  have eq : (guardCounts c h : ℚ) = ∑ t, ∑ u, ∑ d : Fin h → Shift,
      ∑ v : Fin h → Column, f t u (fun j => (d j,v j)) := by
    rw [columns x]
    simp only [Nat.cast_sum,apply_ite ((↑) : ℕ → ℚ),Nat.cast_one,Nat.cast_zero]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    change ∑ v, f t u v = _
    rw [← Equiv.sum_comp (unpair h).symm,Fintype.sum_prod_type]
    rfl
  unfold offsetCost avg
  rw [← sum_div,sum_comm,eq,sum_div]
  conv_rhs => rw [sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_div,sum_comm,div_div]
  conv_rhs => rw [sum_div]
  conv_lhs => rw [sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_div,div_div]
  simp only [Fintype.card_fun,Fintype.card_fin,cardColumn,Nat.cast_pow,
    Nat.cast_ofNat,pow_add,pow_one]
  dsimp only [f]
  ring

end UnionLaw
#print axioms Refresh.two_groups
#print axioms UnionLaw.offsetCost_nonneg
#print axioms UnionLaw.cost_total
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
