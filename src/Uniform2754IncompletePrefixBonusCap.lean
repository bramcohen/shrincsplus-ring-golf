import Uniform2754IncompletePrefixWeightedEnvelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
variable {p : ℚ} {a : Spot → ℚ} {r : Fin q → Spot → ℚ} {R : Spot → Spot → ℚ}

theorem bonusCap (hp : 0 ≤ p) (ha : ∀ z, 0 ≤ a z) (nn : ∀ i z, 0 ≤ r i z)
    (s : Finset Spot) (ys : List (Fin q)) (u : Fin q → Spot)
    (cap : ∀ i ∈ ys, ∀ z, r i z ≤ R (u i) z) :
    Extra.bumps p a r s ys ≤ Extra.bumps p a R s (ys.map u) := by
  induction ys with
  | nil => simp [Extra.bumps]
  | cons i ys ih =>
    have step : Extra.bonus p a r s i ≤ Extra.bonus p a R s (u i) := by
      unfold Extra.bonus
      refine add_le_add le_rfl (sum_le_sum fun z _ => ?_)
      have az := ha z
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (cap i (by simp) z) az) (by positivity)
    have pos : 0 ≤ Extra.bonus p a r s i := by
      refine add_nonneg zero_le_one (sum_nonneg fun z _ => ?_)
      have az := ha z
      have hz := nn i z
      positivity
    rw [Extra.bumps,List.map_cons,Extra.bumps]
    exact mul_le_mul step (ih fun j hj => cap j (List.mem_cons_of_mem _ hj))
      (Extra.boosts hp ha nn (Subset.refl _) ys).1 (pos.trans step)

#print axioms bonusCap
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
