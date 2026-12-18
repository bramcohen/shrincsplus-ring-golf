import Uniform2754OrdinaryHistoryProbePickRemain
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

abbrev Scheme := (Chart → ℚ) → ℚ
structure PricesAt (A : Bundle H) (T : Finset Wide.Ticket) (S : Finset H)
    (K : Scheme) : Prop where
  bill : ∀ f,evaluate A f=K (actual S f)
  linear : ∀ {Y : Type} (s : Finset Y) (g : Y → Chart → ℚ),
    K (fun d => ∑ i ∈ s,g i d) = ∑ i ∈ s,K (g i)
  mono : ∀ g h : Chart → ℚ, (∀ d,respects d T → g d ≤ h d) → K g ≤ K h

theorem respectsPair {A B : Chart} {T : Finset Wide.Ticket}
    (x : respects A T) (y : respects B T) : respects (prepend A B) T := by
  rintro (i|j)
  · exact x i
  exact y j

theorem respectsEmpty (T : Finset Wide.Ticket) : respects vacant T := by
  intro i
  exact nomatch (show Empty from i)

theorem monoStages (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (g f : Chart → ℚ) (le : ∀ d,respects d C → g d ≤ f d) :
    stages J C rule n h k g ≤ stages J C rule n h k f := by
  have sub (v : ℕ) (D : Type) [Fintype D] [DecidableEq D] :
      respects (role D (supportedAt J C v)) C := fun _ => filter_subset _ _
  induction n generalizing h k g f with
  | zero => exact le _ (respectsEmpty C)
  | succ n ih =>
    rw [stages,stages]
    by_cases b : k=0
    · rw [if_pos b,if_pos b];exact le _ (respectsEmpty C)
    rw [if_neg b,if_neg b]
    cases rule h k with
    | stop => exact le _ (respectsEmpty C)
    | draw =>
      apply sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply ih
      · exact fun d hd => le _ (respectsPair (sub v Unit) hd)
    | split c =>
      dsimp only
      split
      · apply sum_le_sum
        intro m _
        apply div_le_div_of_nonneg_right _ (by positivity)
        split
        · exact le _ (sub h (Fin m))
        apply ih
        · exact fun d hd => le _ (respectsPair (sub h (Fin m)) hd)
      exact le _ (respectsEmpty C)

theorem slotOk (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (S : Finset H) :
    PricesAt (run J C rule n h S k) C S (stages J C rule n h k) :=
  ⟨compiled J C rule n h S k,linearStages J C rule n h k,monoStages J C rule n h k⟩

#print axioms slotOk
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
