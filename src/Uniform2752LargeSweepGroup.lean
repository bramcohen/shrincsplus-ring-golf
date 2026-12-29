import Uniform2752LargeSweepCharge
import Uniform2752LargeSweepStep

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]
open scoped Classical

def family (E : X → X → Prop) (A R : Finset X) :=
  univ.filter (admissible E A R)

def direct (E : X → X → Prop) (b : X → ℚ) (e : X → X → ℚ) (A R : Finset X) :=
  ∑ f ∈ family E A R, charge b e R f

theorem charge_nonneg {b : X → ℚ} {e : X → X → ℚ}
    (hb : ∀ x, 0 ≤ b x) (he : ∀ x y, 0 ≤ e x y) (R : Finset X) (f : X → Option X) :
    0 ≤ charge b e R f := by
  refine prod_nonneg fun y _ => ?_
  cases f y with
  | none => exact hb y
  | some x => exact he x y

theorem direct_split (E : X → X → Prop) (b : X → ℚ) (v : Root X)
    (A U W R : Finset X) (hb : ∀ x, 0 ≤ b x) (out : outward E U W) (dis : Disjoint W R) :
    direct E b v.edge (A ∪ U) (W ∪ R) ≤
      ∑ g ∈ matchings R, (if tails g ⊆ U then
        direct E b v.edge A (W ∪ residual R g) else 0) * edges v.edge R g := by
  let F := family E (A ∪ U) (W ∪ R)
  let split := fun f : X → Option X => (newest U R f,earlier U f)
  let T := (matchings R) ×ˢ (univ : Finset (X → Option X))
  let w := fun p : (R → Option X) × (X → Option X) =>
    if tails p.1 ⊆ U ∧ admissible E A (W ∪ residual R p.1) p.2 then
      charge b v.edge (W ∪ residual R p.1) p.2 * edges v.edge R p.1 else 0
  have good (f) (hf : f ∈ F) : admissible E (A ∪ U) (W ∪ R) f := (mem_filter.mp hf).2
  have inv (f) (hf : f ∈ F) : merge R (split f).1 (split f).2 = f :=
    recover_matching (good f hf) out
  have inj : Set.InjOn split (↑F) := by
    intro f hf g hg eq
    exact (inv f hf).symm.trans ((congrArg (fun p => merge R p.1 p.2) eq).trans (inv g hg))
  have sub : F.image split ⊆ T := by
    intro p hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      newest_distinct U R (good f hf).1⟩,mem_univ _⟩
  calc
    _ = ∑ p ∈ F.image split, w p := by
      rw [sum_image inj]
      refine sum_congr rfl fun f hf => ?_
      exact (charge_split (good f hf) out dis b v.edge).trans
        (if_pos ⟨tails_newest U R f,split_valid (good f hf)⟩).symm
    _ ≤ ∑ p ∈ T, w p := by
      refine sum_le_sum_of_subset_of_nonneg sub fun p _ _ => ?_
      unfold w
      split
      · exact mul_nonneg (charge_nonneg hb v.hd _ _) (edges_nonneg v R _)
      · exact le_rfl
    _ = _ := by
      unfold T
      rw [sum_product]
      refine sum_congr rfl fun g _ => ?_
      by_cases h : tails g ⊆ U
      · simp only [w,h,true_and,if_true,direct,family,sum_filter,sum_mul,ite_mul,zero_mul]
      · simp [w,h]

#print axioms direct_split
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
