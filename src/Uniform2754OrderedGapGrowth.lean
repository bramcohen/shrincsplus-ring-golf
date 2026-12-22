import Uniform2754OrderedGapWindow
import Uniform2754OrderedGapMass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
variable {n u b : ℕ} {g : Fin n → Status} {p : Pick (Fin n)} {w : Window}

def growth (n : ℕ) (L : ℕ → ℚ) (t : ℕ) :=
  ∑ r ∈ range (n+1), grantMass n r * L (min n (t+r))

theorem growth_mono {L : ℕ → ℚ} (n : ℕ) (h : Monotone L) : Monotone (growth n L) := by
  intro a b ab
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    (h (min_le_min le_rfl (Nat.add_le_add_right ab r))) (by unfold grantMass; positivity)

theorem step_charge (hi : n ≤ 73) (h : weight g u b p ≠ 0) (r : Describes b g w)
    (i j : Bool) (F : Scalar) (L : ℕ → ℚ) (mono : Monotone L) (pos : ∀ a,0 ≤ L a)
    (nn : ∀ i j w, 0 ≤ F i j w) (le : ∀ i j w, F i j w ≤ L (min n (recentCount w))) :
    avg (fun x => wholeRow u b n w i j F x (load p)) ≤
      16^(load p false + load p true) * L (min n (recentCount w+(load p false+load p true))) := by
  simp_rw [row_clip h r i j F L mono le]
  let d := L (min n (recentCount w+(load p false+load p true)))
  let f : Scalar := fun i j w => min (F i j w) d
  have np : ∀ i j w, 0 ≤ f i j w := fun i j w => le_min (nn i j w) (pos _)
  have bd : ∀ i j w, f i j w ≤ d := fun _ _ _ => min_le_right ..
  by_cases z : load p false + load p true = 0
  · exact (zeroLong h r i j np bd z).trans (by simp only [d,z,pow_zero,one_mul,le_refl])
  have s := capLoads r h
  exact extraLong h r i j np bd (by omega) (by omega)

theorem step_growth (hu : Width u) (hb : b < 11) (hi : n ≤ 73) (r : Describes b g w)
    (i j : Bool) (F : Scalar) (L : ℕ → ℚ) (mono : Monotone L) (pos : ∀ a,0 ≤ L a)
    (nn : ∀ i j w, 0 ≤ F i j w) (le : ∀ i j w, F i j w ≤ L (min n (recentCount w))) :
    (∑ p : Pick (Fin n), weight g u b p * avg (fun x => wholeRow u b n w i j F x (load p))) ≤
      growth n L (recentCount w) := by
  refine le_trans (sum_le_sum ?_) (charge_growth hu hb r.reach r _ L pos)
  intro p _
  by_cases h : weight g u b p = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left (step_charge hi h r i j F L mono pos nn le)
    (prod_nonneg fun _ _ => rateNonneg ..)

#print axioms step_growth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
