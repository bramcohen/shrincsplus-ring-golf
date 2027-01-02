import Uniform2752LargeFirstReadHeadSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

theorem assign_embed {k n : ℕ} (e : X → X → ℚ) (nn : ∀ x y, 0 ≤ e x y)
    (S U : Finset X) (v : Fin n ≃ ↥S) (src : Fin k → X)
    (cover : U ⊆ univ.image src) :
    assignCost e S U ≤ ∑ g : Fin n ↪ Fin k, ∏ j, e (src (g j)) (v j).val := by
  let encode := fun (g : Fin n ↪ Fin k) (y : ↥S) => src (g (v.symm y))
  let val := fun f : ↥S → X => ∏ y, e (f y) y.val
  have sub : injections S U ⊆ univ.image encode := by
    intro f hf
    obtain ⟨inj,mem⟩ := (mem_filter.mp hf).2
    have hit (j : Fin n) : ∃ a, src a = f (v j) := by
      obtain ⟨a,_,eq⟩ := mem_image.mp (cover (mem (v j)))
      exact ⟨a,eq⟩
    choose g eq using hit
    have gi : Function.Injective g := by
      intro i j h
      exact v.injective (inj ((eq i).symm.trans ((congrArg src h).trans (eq j))))
    refine mem_image.mpr ⟨⟨g,gi⟩,mem_univ _,?_⟩
    funext y
    exact (eq (v.symm y)).trans (congrArg f (v.apply_symm_apply y))
  have pos (f : ↥S → X) : 0 ≤ val f := prod_nonneg fun _ _ => nn _ _
  unfold assignCost
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub fun f _ _ => pos f) ?_
  refine (sum_image_le_of_nonneg (fun f _ => pos f)).trans ?_
  refine le_of_eq (sum_congr rfl fun g _ => ?_)
  unfold val
  rw [← Equiv.prod_comp v]
  simp [encode]
end
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

def headOrder (W : Finset X) : Fin W.card ≃ ↥W :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm

theorem embed_bound {k : ℕ} (e : X → X → ℚ) (nn : ∀ x y, 0 ≤ e x y)
    (W U : Finset X) (src : Fin k → X) (edge : Fin W.card → Fin k → ℚ)
    (cover : U ⊆ univ.image src)
    (le : ∀ j x, e (src x) (headOrder W j).val ≤ edge j x) :
    assignCost e W U ≤ ∑ g : Fin W.card ↪ Fin k, ∏ j, edge j (g j) :=
  (assign_embed e nn W U (headOrder W) src cover).trans (sum_le_sum fun g _ =>
    prod_le_prod (fun _ _ => nn _ _) (fun j _ => le j (g j)))

omit [Fintype X] [DecidableEq X] in
theorem heads_prod (u : X → ℚ) (W : Finset X) :
    (∏ j, u (headOrder W j).val) = ∏ x ∈ W, u x := by
  rw [← prod_attach W]
  exact Equiv.prod_comp (headOrder W) (fun y : ↥W => u y.val)

theorem list_bound {Y : Type} {m k : ℕ} (F : Finset Y) (cost : Y → ℚ)
    (A B : Y → Finset X) (e : X → X → ℚ) (nn : ∀ x y, 0 ≤ e x y)
    (W V : Finset X) (large : Y → Fin m → X) (small : Y → Fin k → X)
    (a : Fin W.card → Fin m → ℚ) (b : Y → Fin V.card → Fin k → ℚ)
    (c0 : ∀ y ∈ F, 0 ≤ cost y)
    (ca : ∀ y ∈ F, A y ⊆ univ.image (large y))
    (cb : ∀ y ∈ F, B y ⊆ univ.image (small y))
    (ha : ∀ y ∈ F, ∀ j x, e (large y x) (headOrder W j).val ≤ a j x)
    (hb : ∀ y ∈ F, ∀ j x, e (small y x) (headOrder V j).val ≤ b y j x) :
    ∑ y ∈ F, cost y * (assignCost e W (A y) * assignCost e V (B y)) ≤
      (∑ g : Fin W.card ↪ Fin m, ∏ j, a j (g j)) *
        ∑ y ∈ F, cost y * (∑ g : Fin V.card ↪ Fin k, ∏ j, b y j (g j)) := by
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  have h := embed_bound e nn W (A y) (large y) a (ca y hy) (ha y hy)
  have l := embed_bound e nn V (B y) (small y) (b y) (cb y hy) (hb y hy)
  rw [mul_left_comm _ (cost y)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h l (assign_nonneg _ nn _ _)
    ((assign_nonneg _ nn _ _).trans h)) (c0 y hy)
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
