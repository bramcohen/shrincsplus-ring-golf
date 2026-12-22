import Uniform2754OrderedGapGrowth
import Uniform2754OrderedGapTiers

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
variable {n u c : ℕ} {g : Fin n → Status} {p : Pick (Fin n)} {w : Window}

/-- Maximal rate profile at a specified recent count. Only the first readout
of each block can include a middle rate. -/
def maxTier (c t : ℕ) : Tier :=
  ⟨t,min 3 t,min (t-min 3 t) (if c=0 then 1 else 0)⟩

theorem maxTier_ok (c t : ℕ) (ht : t ≤ n) : Tier.ok n (maxTier c t) := by
  simp only [Tier.ok,maxTier]
  split <;> omega

theorem maxTier_mono (c : ℕ) {s t : ℕ} (h : s ≤ t) : (maxTier c s).Below (maxTier c t) := by
  simp only [Tier.Below,maxTier]
  split <;> omega

theorem read_below {s : Summary} (fit : FitsSummary n w s) (c r : ℕ) :
    (grouping n c s r).Below (maxTier c (min n (r+w.x+w.y+w.z))) := by
  have h := grouping_below fit c r
  have ht : (upperTier n c w r).Below (maxTier c (min n (r+w.x+w.y+w.z))) := by
    have hx : (if w.tx=0 then 0 else 1 : ℕ) ≤ 1 := by split <;> omega
    have hy : (if w.ty=0 then 0 else 1 : ℕ) ≤ 1 := by split <;> omega
    have hz : (if c<2 then w.z else 0) ≤ w.z := by split <;> omega
    have hm : (if c=0 ∧ w.tz≠0 then 1 else 0 : ℕ) ≤ (if c=0 then 1 else 0) := by
      split_ifs <;> omega
    simp only [Tier.Below,upperTier,maxTier]
    omega
  exact ⟨h.1.trans ht.1,h.2.1.trans ht.2.1,h.2.2.trans ht.2.2⟩

theorem final_charge (b : Fin 11) (hc : c<4) (hi : n ≤ 73)
    (h : weight g u b.val p ≠ 0) (r : Describes b.val g w) (i : Bool)
    (V : Summary → ℕ → ℚ) (L : ℕ → ℚ)
    (nn : ∀ s a, 0 ≤ V s a)
    (le : ∀ s w, FitsSummary n w s → ∀ a, V s a ≤ L (min n (a+w.x+w.y+w.z))) :
    shortCell u n b c (atAge b.val g 0).card i (V (summary b.val g)) (load p false) (load p true) ≤
      16^(load p false+load p true) * L (min n (recentCount w+(load p false+load p true))) := by
  have z := capLoads r h
  have uV := le _ _ (FitsSummary.ofDesc r) ((atAge b.val g 0).card+load p false+load p true)
  rw [show (atAge b.val g 0).card + load p false + load p true + w.x+w.y+w.z =
    recentCount w+(load p false+load p true) by rw [r.k]; unfold recentCount; omega] at uV
  by_cases e : load p false + load p true = 0
  · refine (zeroShort b hc i _ h r.reach.1 (nn _) e).trans ?_
    simpa only [e,pow_zero,one_mul] using uV
  exact (extraShort b hc i _ h r.reach.1 (nn _) (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_left uV (by positivity))

theorem final_growth (hu : Width u) (b : Fin 11) (hc : c<4) (hi : n ≤ 73)
    (r : Describes b.val g w) (i : Bool) (V : Summary → ℕ → ℚ) (L : ℕ → ℚ)
    (pos : ∀ a, 0 ≤ L a) (nn : ∀ s a, 0 ≤ V s a)
    (le : ∀ s w, FitsSummary n w s → ∀ a, V s a ≤ L (min n (a+w.x+w.y+w.z))) :
    avg (fun f => compressed b c u (stencil b.val f)
      (fun g' => V (summary b.val g')) i g) ≤ growth n L (recentCount w) := by
  unfold compressed
  have linear {A B : Type} [Fintype A] [Fintype B] (W : B → ℚ) (X : A → B → ℚ) :
      avg (fun a => ∑ r,W r*X a r) = ∑ r,W r * avg (fun a => X a r) := by
    unfold avg
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun _ _ => by rw [←mul_sum,mul_div_assoc]
  rw [linear]
  refine le_trans (sum_le_sum ?_) (charge_growth hu b.isLt r.reach r _ L pos)
  intro p _
  by_cases h : weight g u b.val p = 0
  · simp [h]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => rateNonneg ..)
  have v := final_charge b hc hi h r i V L nn le
  rw [shortCell,countsLoad] at v
  exact v

#print axioms final_growth
#print axioms final_charge
#print axioms read_below
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
