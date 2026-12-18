import Uniform2754ChainRepairGapClipCost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

theorem checkedRow (hu : Width u) (hb : b < 11) (h : Describes b g w)
    {A : ℕ → ℕ → ℚ} {q : ℚ} {cut : ℕ} (X : Pick (Fin n) → ℚ)
    (e : ∀ p,X p = A (load p false) (load p true))
    {d : ℚ} (hd : 0 ≤ d)
    (t : ∀ p : Pick (Fin n),weight g u b p ≠ 0 → X p ≤ 16^(load p false+load p true)*d)
    (r : packed u b n (summary b g) (clipped n (w.k+w.x) cut A d) ≤ q) :
    (∑ p,weight g u b p * X p) ≤ q := by
  refine le_trans ?_ ((tabulate hu hb h.reach _ ?_).trans r)
  · refine sum_le_sum fun p _ => ?_
    by_cases h0 : weight g u b p=0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => rateNonneg ..)
    have m := capLoads h h0
    rw [e,clipped,if_neg (not_lt.mpr m)]
    split
    · exact le_max_right ..
    rw [←e]
    exact t p h0
  intro x y
  unfold clipped
  split_ifs
  · exact le_rfl
  · exact le_max_left ..
  exact mul_nonneg (by positivity) hd
#print axioms checkedRow
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
