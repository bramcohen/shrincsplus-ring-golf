import Uniform2754ChainRadiusProofJointMonotoneCore
import Uniform2754ChainRadiusProofJointShare
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem zeroOwners (L : List Assignment.Block) :
    Assignment.aggregate L (fun _ _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons c L ih => simp only [Assignment.aggregate,Assignment.category,ih,mul_zero,sum_const_zero]

theorem noSweep (L : List Group) :
    jointSweep L (fun _ _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons c L ih => simp only [jointSweep,ih,mul_zero,sum_const_zero]

theorem noLane (cs : List Group) (age m D : ℕ)
    (ha : age ≤ 1) (sz : span cs ≤ 28) (hm : m ≤ 28)
    (same : ∀ c ∈ cs,c.age=age)
    (safe : jointPack (29-age) 1 (cs.map (setLane 1)) < 2^128)
    (excess : span cs < m+D) : lanePrice cs age m D = 0 := by
  rw [←laneRead cs age m D ha sz hm same safe,←noSweep (cs.map (setLane 1))]
  refine sweepCongr _ _ _ fun a L hit => ?_
  have cond : ∀ c ∈ cs.map (setLane 1), c.lane=1 ∧ c.age=age := by
    intro c hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    exact ⟨rfl,same t ht⟩
  obtain ⟨⟨u,hu,e,eq⟩,s⟩ := laneHit hit 1 age cond
  have z : span (cs.map (setLane 1)) = span cs := by simp [span,setLane,List.map_map,Function.comp_def]
  rw [←zeroOwners (L.map blocks)]
  apply monoAggregate _ age s
  intro i hi
  rw [if_neg (by omega),mul_zero]

theorem overfull {b A : ℕ} (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28)
    (eb : mass freq (fun _ => 1) = b) (ea : mass freq (fun c => c.2.2.2) = A)
    (p t D k : ℕ) (hp : p ≤ b) (ht : t ≤ p)
    (bad : ¬(t+k ≤ A ∧ A+(p-t)+(D-k) ≤ b)) (bit : Bool) :
    lots freq (p-t) t bit D k = 0 := by
  have sizes' := sizes freq
  have eq : tierSize freq 1 = A := by rw [←ea];simp [tierSize,mass,ten,tier]
  have x : span (hotGroups freq) = A := by
    simp [span,hotGroups,hotCodes,groupOf];omega
  have y : span (coldGroups freq)+A=b := by
    simp [span,coldGroups,coldCodes,groupOf];omega
  unfold lots
  by_cases h : t+k ≤ A
  · have z := noLane (coldGroups freq) 0 (p-t) (D-k) (by omega) (spanBound freq n).1
      (by omega) (by simp [coldGroups,coldCodes,groupOf]) (coldSize freq n) (by omega)
    simp [z]
  have z := noLane (hotGroups freq) 1 t k (by omega) (spanBound freq n).2
    (by omega) (by simp [hotGroups,hotCodes,groupOf]) (hotSize freq n) (by omega)
  have g := laneGrowth freq n t k
  rw [z] at g
  have g0 := le_antisymm g (show (0:ℚ) ≤ lanePrice (quietGroups freq) 1 t k from Nat.cast_nonneg _)
  simp [z,g0]

theorem reachableLookup {b A : ℕ} (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28)
    (eb : mass freq (fun _ => 1) = b) (ea : mass freq (fun c => c.2.2.2) = A)
    {Y Z : ℕ → ℕ → Channel}
    (h : ∀ p ≤ b, ∀ t ≤ p, ∀ a D, D ≤ b-p → ∀ k ≤ D, t+k ≤ A →
      A+(p-t)+(D-k) ≤ b → Y p t a D k ≤ Z p t a D k) :
    lookup b A freq Y ≤ lookup b A freq Z := by
  unfold lookup dotCost
  refine sum_le_sum fun p hp => sum_le_sum fun t ht => sum_le_sum fun D hD => sum_le_sum fun k hk => ?_
  have ht' := mem_range.mp (mem_filter.mp ht).1
  simp only [mem_range] at hp hD hk
  by_cases hl : t+k ≤ A ∧ A+(p-t)+(D-k) ≤ b
  · have g (a : Bool) := h p (by omega) t (by omega) a D (by omega) k (by omega) hl.1 hl.2
    exact add_le_add (mul_le_mul_of_nonneg_left (g false)
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (laneGrowth freq n t k))))
      (mul_le_mul_of_nonneg_left (g true) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  simp [overfull freq n eb ea p t D k (by omega) (by omega) hl]
#print axioms reachableLookup
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
