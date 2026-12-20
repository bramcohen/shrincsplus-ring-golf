import Uniform2754HighSourceOrderedEventOrdTransferPrices
import Uniform2754HighSourceOrderedEventOrdWordCore

/-! Deduct the all-empty trajectory exactly once. The forest reduction
is a per-family inequality and does not assume a total budget. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

namespace ForestCert.WordDP
open ForestMass
set_option maxRecDepth 6000
variable (large wide z : Bool) (w : ℕ → Bool) (path : ℕ → Site)
local notation "R" => fullRoots path w
local notation "J" => (fun Y : Family 46 => jointCharge large wide z w path Y)

structure TransferWitness (σ : Type) where
  chain : RequestChain σ
  prices : chain.Prices 34
  empty : chain.EmptyRoute 34
  fit : prices.bound ≤ 26/21
  cover : ∀ Y ∈ middle R 46 36, J Y ≤ chain.mass 34 (readDay Y)

private theorem late_bound {N : ℕ} (hn : N ≤ 46)
    (roots : ℕ → Slice) (g : Family N → ℝ)
    (hz : ∀ Y, ¬ TailEmpty N Y → g Y = 0)
    {σ : Type} {C : RequestChain σ} (E : C.EmptyRoute 34)
    (P : C.Prices 34) (fit : P.bound ≤ 26/21)
    (cover : ∀ Y ∈ middle roots N 36, g Y ≤ C.mass 34 (readDay Y)) :
    ∑ Y ∈ RunChain.late roots N, g Y ≤ 5/21 := by
  rw [← sum_filter_add_sum_filter_not _ (TailEmpty 46) g]
  have htail : ∑ Y ∈ (RunChain.late roots N).filter (fun Y => ¬ TailEmpty 46 Y), g Y = 0 := by
    apply sum_eq_zero
    intro Y hy
    exact hz Y fun h => (mem_filter.mp hy).2 (fun i hi => h i (by omega))
  rw [htail, add_zero]
  have h0 : (fun _ => ∅) ∉ middle roots N 36 := by
    intro h
    exact (mem_erase.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).1 rfl
  have he : readDay (N := N) (fun _ => ∅) = fun _ => ∅ := by
    funext t
    simp [readDay]
  have h := RequestChain.excess_le E P readDay _ _ h0 he
    (RunChain.separate roots N 36)
  refine (sum_le_sum cover).trans (h.trans ?_)
  linarith only [fit]

theorem joint_of_transfer {σ : Type}
    (D : TransferWitness large wide z w path σ) :
    ∑ Y ∈ RunChain.late R 46, J Y ≤ 5/21 :=
  late_bound le_rfl R J (fun Y hy => charge_terminal large wide z w path (Y := Y) hy)
    D.empty D.prices D.fit D.cover

theorem joint_target_of_transfer
    (wit : ∀ (l u f : Bool) (v : ℕ → Bool), v 9 = true →
      ∃ σ : Type, Nonempty (TransferWitness l u f v (Reflect.path v) σ)) :
    JointTarget := by
  intro l u f v hv
  obtain ⟨σ, ⟨D⟩⟩ := wit l u f v hv
  exact joint_of_transfer l u f v _ D

#print axioms joint_target_of_transfer
end ForestCert.WordDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
