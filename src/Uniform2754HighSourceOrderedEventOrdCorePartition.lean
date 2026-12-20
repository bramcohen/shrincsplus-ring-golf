import Uniform2754HighSourceOrderedEventOrdPinConfigurations
import Uniform2754HighSourceOrderedEventOrdForestTerminal
import Uniform2754HighSourceOrderedEventOrdCorePath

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

def partition (N : ℕ) :=
  ∑ U ∈ configurations R, ForestJoint.joint R B U e N

theorem partition_eq {N : ℕ} (lo : 45 ≤ N) (hi : N ≤ 46) :
    partition h path N = (∑ Y ∈ RunChain.late R N, jointCharge h path Y) + 1 := by
  have hA : ∀ t, 0 ≤ A t := fun _ => le_max_right _ _
  have hB : ∀ t, 0 ≤ B t := fun _ => le_max_right _ _
  have he : ∀ t x, 0 ≤ e t x := bearing_nonneg rateOK hB (table_nonneg rateOK hA hB 46)
  have hR (t : ℕ) : R t = ∅ ∨ ∃ y, R t = {y} := by
    unfold fullRoots
    split
    · exact Or.inr ⟨_,rfl⟩
    · exact Or.inl rfl
  have hz : ForestJoint.joint R B ∅ e N = 1 := by
    rw [joint_coeff _ _ _ _ hR]
    exact (peel_forest («R» := R) ∅ N he hB).unit
  have ht : ∑ Y ∈ RunChain.tail R N 46, jointCharge h path Y = 0 := by
    apply sum_eq_zero
    intro Y hy
    apply charge_terminal
    exact fun hd => (mem_filter.mp hy).2 (fun i hi' => hd i (by omega))
  have hem : ∅ ∈ configurations R := by simp [configurations,paired]
  rw [← sum_filter_add_sum_filter_not _ (TailEmpty 46) (jointCharge h path)]
  change partition h path N =
    ((∑ Y ∈ middle R N 36, jointCharge h path Y) +
      ∑ Y ∈ RunChain.tail R N 46, jointCharge h path Y) + 1
  rw [ht,add_zero,partition,← sum_erase_add _ _ hem,hz,← configs_image R lo,
    sum_image pins_inj.injOn]
  rfl

include hp in
theorem late_partition {N : ℕ} (lo : 45 ≤ N) (hi : N ≤ 46)
    (hc : partition h path N ≤ 26/21) :
    woLate2 Q r F R A B N ≤ 1/4 := by
  apply late_le h path hp hi
  rw [partition_eq h path lo hi] at hc
  linarith

include hp in
theorem core_reference
    (hl : woLate2 Q r F (fullRoots (reference h) b) A B 46 ≤ 1/4)
    {roots : ℕ → Finset Site} (hs : ∀ t, roots t ⊆ R t)
    {n : ℕ} (hn : n ≤ 46) :
    GC Q r F roots A B n 0 ∅ ≤ 13/10 := by
  have hA : ∀ t, 0 ≤ A t := fun _ => le_max_right _ _
  have hB : ∀ t, 0 ≤ B t := fun _ => le_max_right _ _
  apply (core_horizon rateOK hA hB hs hn 0 ∅).trans
  rw [core_path path (reference h) b hp (reference_step h)]
  exact core_cap_of_late h (reference h) (reference_step h) hl (fun _ => Subset.rfl) le_rfl

include hp in
theorem core_partition (hc : partition h (reference h) 46 ≤ 26/21)
    {roots : ℕ → Finset Site} (hs : ∀ t, roots t ⊆ R t)
    {n : ℕ} (hn : n ≤ 46) :
    GC Q r F roots A B n 0 ∅ ≤ 13/10 :=
  core_reference h path hp
    (late_partition h (reference h) (reference_step h) (N := 46) (by decide) le_rfl hc) hs hn

#print axioms core_partition
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
