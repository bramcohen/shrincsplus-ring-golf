import Uniform2752InteriorBandFlag

/-! Exchange the finite physical successor sum with the list
of first-date alternatives. Alternatives can share successors. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X : Type} [Fintype X]

def mixture (ds : List Change) (H : ℕ → ℚ) (w : Change → X → ℚ) (x : X) :=
  (ds.map fun d => w d x * H d.1).sum

theorem exchange_mix (ds : List Change) (H : ℕ → ℚ) (w : Change → X → ℚ) (v : X → ℚ) :
    ∑ x, mixture ds H w x * v x =
      (ds.map fun d => (∑ x, w d x * v x) * H d.1).sum := by
  induction ds with
  | nil => simp [mixture]
  | cons d ds ih =>
    have eq (x : X) : mixture (d::ds) H w x * v x =
        w d x * v x * H d.1 + mixture ds H w x * v x := by
      rw [mixture,List.map_cons,List.sum_cons,add_mul,mul_right_comm]
      rfl
    simp_rw [eq]
    rw [sum_add_distrib,← sum_mul,ih,List.map_cons,List.sum_cons]

theorem mixture_bound (den front c : ℕ) (V : QFlags) (Z : QChanges) (fi : FlagIn)
    (b : Bool) (hc : c < fi.mix.length) (H : ℕ → ℚ) (w : Change → X → ℚ)
    (v : X → ℚ) (hv : ∀ x, 0 ≤ v x)
    (H0 : ∀ d ∈ changes V Z fi, 0 ≤ H d.1)
    (w0 : ∀ d ∈ changes V Z fi, ∀ x, 0 ≤ w d x)
    (cap : ∀ d, H d ≤ (((fi.mix.getD c []).getD d 0 : ℕ) : ℚ) / front)
    (bound : ∀ d ∈ changes V Z fi,
      ∑ x, w d x * v x ≤ component b (qat d.2 c) / den) :
    ∑ x, mixture (changes V Z fi) H w x * v x ≤
      component b (qat (qflagStep den front V Z true fi).1 c) := by
  rw [exchange_mix]
  exact first_bound _ _ _ _ _ _ _ hc H (fun d => ∑ x, w d x * v x) H0
    (fun d hd => sum_nonneg fun x _ => mul_nonneg (w0 d hd x) (hv x)) cap bound

#print axioms mixture_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
