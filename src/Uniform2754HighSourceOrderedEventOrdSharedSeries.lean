import Uniform2754HighSourceOrderedEventOrdPinCount
import Uniform2754HighSourceOrderedEventOrdPinSeries
import Uniform2754HighSourceOrderedEventOrdSharedSize

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset ForestMass RunChain PinFlow PinFlow.Route
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable (h : Bool) (path : ℕ → Site)
  (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))
local notation "b" => Rows.bits (rows h)
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S

theorem sharedTerm_nonneg (U : Finset Pin) : 0 ≤ sharedTerm h path U := by
  have hA : ∀ t, 0 ≤ A t := fun _ => le_max_right _ _
  have hB : ∀ t, 0 ≤ B t := fun _ => le_max_right _ _
  have he : ∀ t x, 0 ≤ e t x := bearing_nonneg rateOK hB (table_nonneg rateOK hA hB 46)
  have hr (p : Pin) : 0 ≤ rawSolo R e p := by
    unfold rawSolo
    split
    · exact he _ _
    · exact orph_nonneg he _ _
  refine mul_nonneg ?_ (prod_nonneg fun t _ => sum_nonneg fun V _ =>
    day_nonneg B _ hB hr _ _ _)
  have peel := peel_forest («R» := R) U 46 he (fun _ => le_rfl : ∀ _ : ℕ, (0:ℚ) ≤ 0)
  exact coeff_nonneg peel.rest U

theorem shared_bound_of_layers {σ : ℝ} (budget : LayerBudget h path σ) :
    sharedCost h path 46 ≤ 1987/10000 := by
  rw [shared_window h path (by decide : 45 ≤ 46)]
  exact series_bound (rectangle R) (sharedTerm h path)
    budget.nonneg budget.step
    (sum_nonneg fun U _ => sharedTerm_nonneg h path U) (by norm_num) budget.start

theorem budget_of_pairs {σ : ℝ} (hs : 0 ≤ σ) (hc : σ < 1)
    (hins : sharedAddTwo h path σ)
    (start : sharedLayer h path 2 + sharedLayer h path 3 ≤ (1-σ)*(1987/10000)) :
    LayerBudget h path σ :=
  ⟨hs,hc,(addTwo_iff _ _ _).mp hins,start⟩

include hp in
theorem core_of_layers {σ : ℝ} (budget : LayerBudget h (reference h) σ)
    {roots : ℕ → Finset Site} (hs : ∀ t, roots t ⊆ R t)
    {n : ℕ} (hn : n ≤ 46) :
    GC Q r F roots A B n 0 ∅ ≤ 13/10 :=
  core_of_shared h path hp (shared_bound_of_layers h _ budget) hs hn

#print axioms budget_of_pairs
#print axioms core_of_layers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
