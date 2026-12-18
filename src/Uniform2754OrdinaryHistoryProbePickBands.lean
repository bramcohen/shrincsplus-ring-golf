import Uniform2754OrdinaryHistoryProbePickGuide
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

abbrev Band := Fin 5

theorem collect {A : Type} (S : Finset A) (V : A → ℚ) (W : Band → A → ℚ)
    (h : ∀ a,V a ≤ ∑ j,W j a) :
    ∑ a ∈ S,V a ≤ ∑ j,∑ a ∈ S,W j a := by
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun a _ => h a

theorem ratios (c v : ℚ) (w : Band → ℚ) (p : 0 ≤ c) (h : v ≤ ∑ j,w j) :
    v/c ≤ ∑ j,w j/c := by
  rw [← sum_div]
  exact div_le_div_of_nonneg_right h p

theorem shares (c v : ℚ) (w : Band → ℚ) (p : 0 ≤ c) (h : v ≤ ∑ j,w j) :
    c*v ≤ ∑ j,c*w j := by
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h p

theorem collectAvg {A : Type} [Fintype A] (V : A → ℚ) (W : Band → A → ℚ)
    (h : ∀ a,V a ≤ ∑ j,W j a) : avg V ≤ ∑ j,avg (W j) := by
  unfold avg
  exact ratios _ _ _ (Nat.cast_nonneg _) (collect _ _ _ h)

theorem collectJoint (g : H → Status) (u b k : ℕ) (f : Fin 4 → Bool) (m : Mask)
    (V : (H → Choice) → (H → Fin (radix b)) → ℚ)
    (W : Band → (H → Choice) → (H → Fin (radix b)) → ℚ)
    (h : ∀ r t,V r t ≤ ∑ j,W j r t) :
    jointSum g u b f m defer (Paired.History2754Arrival.kept (b:=b) k m g V) / (radix b:ℚ)^Fintype.card H ≤
      ∑ j,jointSum g u b f m defer (Paired.History2754Arrival.kept (b:=b) k m g (W j)) / (radix b:ℚ)^Fintype.card H := by
  refine ratios _ _ _ (by positivity) ?_
  unfold jointSum
  refine collect _ _ _ fun a => collect _ _ _ fun i => collect _ _ _ fun z => ?_
  dsimp only
  refine shares _ _ _ (prod_nonneg fun _ _ => Paired.costPos ..) ?_
  unfold Paired.History2754Arrival.kept
  by_cases e : Paired.History2754Arrival.count g (Paired.picked i) < k+m.card*2
  · simp only [if_pos e]
    exact h _ _
  simp only [if_neg e,sum_const_zero,le_refl]

#print axioms collectJoint
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
