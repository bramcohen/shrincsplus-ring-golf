import Uniform2752LocalFourCost
import Uniform2754OrdinaryHistoryProbePickBandsFinal
import Uniform2754OrdinaryHistoryOmit

/-! Statement and proofs; built by the lead before landing.

LocalFour section 5: the loss bands keep the first bound. The cost of a row enters the band
price only through `limitedRow C`, and every step is a sum with nonnegative weights, so
`bill C cut j` is monotone in the row cost: `last_mono`, `jointSum_mono`, `mask_mono`, `exit_mono`,
`step_mono`, `run_mono`, `root_mono`, `bill_mono`. `localFour_bill_le` compares the band bill of
`localFour choose` with that of `netComputed choose`. -/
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

theorem last_mono (u k : ℕ) {C C' : RowCost H}
    (h : ∀ m g r z,limitedRow C m g r z ≤ limitedRow C' m g r z)
    (s : Bool) (l : Mask) (a : ℕ) (j : Band) (m : Mask) (g : H → Status) (r : H → Choice) :
    last u k C s l a j m g r ≤ last u k C' s l a j m g r := by
  unfold last plainKeep
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => Paired.costPos _ _ _ _ _)
  dsimp only
  split_ifs <;> first | exact h _ _ _ _ | exact le_rfl

theorem jointSum_mono (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool) (m : Mask)
    (mark : (H → Choice) → H → Bool)
    {V V' : (H → Choice) → (H → Fin (radix b)) → ℚ} (hV : ∀ r z,V r z ≤ V' r z) :
    jointSum g u b f m mark V ≤ jointSum g u b f m mark V' := by
  unfold jointSum
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro z _
  dsimp only
  exact mul_le_mul_of_nonneg_left (hV _ _) (prod_nonneg fun j _ => Paired.costPos _ _ _ _ _)

theorem mask_mono (g : H → Status) (u k : ℕ) (f : Fin 4 → Bool) (l m : Mask) {C C' : RowCost H}
    (h : ∀ m g r z,limitedRow C m g r z ≤ limitedRow C' m g r z)
    (s : Bool) (a : ℕ) (j : Band) :
    mask g u k f l m C s a j ≤ mask g u k f l m C' s a j := by
  unfold mask
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply jointSum_mono
  intro r z
  unfold Paired.History2754Arrival.kept
  split_ifs
  · unfold afterCost
    exact mul_le_mul_of_nonneg_left (last_mono u k h s l a j m g r) (nonnegAvg _)
  · exact le_rfl

theorem exit_mono (u k : ℕ) (d : Fin 4) {C C' : RowCost H}
    (h : ∀ m g r z,limitedRow C m g r z ≤ limitedRow C' m g r z)
    (x : Bits 4) (i s : Bool) (g : H → Status) (a : ℕ) (j : Band) :
    exit u k d C x i s g a j ≤ exit u k d C' x i s g a j := by
  unfold exit
  exact max_le_max le_rfl (sum_le_sum fun m _ => mask_mono _ _ _ _ _ _ h _ _ _)

theorem step_mono (u b k : ℕ) (f : Fin 4 → Bool) {Q Q' : ℕ → Paired.Local H}
    (hQ : ∀ a i s g,Q a i s g ≤ Q' a i s g) (i s : Bool) (g : H → Status) (a : ℕ) :
    step u b k f Q i s g a ≤ step u b k f Q' i s g a := by
  unfold step
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply jointSum_mono
  intro r z
  unfold Paired.History2754Arrival.kept
  split_ifs
  · unfold quoteWord
    exact mul_le_mul_of_nonneg_left (hQ _ _ _ _) (nonnegAvg _)
  · exact le_rfl

theorem run_mono (u k : ℕ) (d : Fin 4) {C C' : RowCost H}
    (h : ∀ m g r z,limitedRow C m g r z ≤ limitedRow C' m g r z) (j : Band) :
    ∀ p a i s g,run u k d C j p a i s g ≤ run u k d C' j p a i s g := by
  intro p
  induction p with
  | zero =>
    intro a i s g
    simp only [run]
    exact Reentry.avgMono fun x => exit_mono u k d h x i s g a j
  | succ p ih =>
    intro a i s g
    simp only [run]
    exact Reentry.avgMono fun f => step_mono _ _ _ _ ih i s g a

theorem root_mono (u k : ℕ) (d : Fin 4) {C C' : RowCost H}
    (h : ∀ m g r z,limitedRow C m g r z ≤ limitedRow C' m g r z) (j : Band) :
    root u k d C j ≤ root u k d C' j := by
  unfold root Paired.normalized Paired.numerator
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  exact mul_le_mul_of_nonneg_left (run_mono u k d h j 7 0 _ _ _) (by positivity)

theorem bill_mono {C C' : Costs}
    (h : ∀ k n d m g r z,limitedRow (C k n d) m g r z ≤ limitedRow (C' k n d) m g r z)
    (cut : ℕ) (j : Band) :
    tableCost (bill C cut j) ≤ tableCost (bill C' cut j) := by
  apply tableMono
  intro k i
  unfold bill
  split_ifs
  · exact le_rfl
  · exact sum_le_sum fun d _ =>
      mul_le_mul_of_nonneg_left (root_mono _ _ _ (h k (i.val+1) d) j) (Load.capPos k)

theorem localFour_bill_le (choose : Guide) (cut : ℕ) (j : Band) :
    tableCost (bill (localFour choose) cut j) ≤ tableCost (bill (netComputed choose) cut j) := by
  apply bill_mono
  intro k n d m g r z
  unfold limitedRow
  exact min_le_min (localFour_le_left choose k n d m g r z) le_rfl

#print axioms bill_mono
#print axioms localFour_bill_le
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
