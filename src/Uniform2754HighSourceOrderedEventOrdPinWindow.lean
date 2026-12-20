import Uniform2754HighSourceOrderedEventOrdPinDates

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

theorem shared_window {N : ℕ} (hn : 45 ≤ N) :
    sharedCost h path N =
      ∑ U ∈ (rectangle R).powerset.filter (fun U => 2 ≤ U.card),
        shared R e N U * completion R B (rawSolo R e) U := by
  have hr (t : ℕ) : ∃ x, R t ⊆ {x} := by
    refine ⟨rt path b (t-1),?_⟩
    unfold fullRoots
    split
    · exact Subset.rfl
    · exact empty_subset _
  rw [sharedCost,clusters_eq R hn hr]
  refine sum_congr rfl fun U hu => ?_
  rw [forced_eq R B _ hn (mem_powerset.mp (mem_filter.mp hu).1)]

#print axioms shared_window
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
