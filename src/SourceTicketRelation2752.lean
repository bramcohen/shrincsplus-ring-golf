import SourceTicketLinear2752
/-! SourceLean2752.md, Relational induction for rear tickets. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option autoImplicit false
namespace MenuDP

structure Compatible (P : Tickets → Tickets → Prop) : Prop where
  sum : ∀ (U : Finset ℕ) (f g : ℕ → Tickets), (∀ i ∈ U, P (f i) (g i)) →
    P (∑ i ∈ U, f i) (∑ i ∈ U, g i)
  scale : ∀ b x y, P x y → P (chargeN b x) (chargeN b y)

namespace Compatible
variable {P : Tickets → Tickets → Prop}

theorem iterate {V W : NOp} (step : ∀ x y, P x y → P (V x) (W y))
    {x y : Tickets} (a : P x y) (m : ℕ) : P (many V x m) (many W y m) := by
  induction m with
  | zero => exact a
  | succ m ih => exact step _ _ ih

theorem cooked (p : Compatible P) (R : Recipe) (V W : ℕ → NOp)
    (step : ∀ i x y, P x y → P (V i x) (W i y))
    {x y : Tickets} (a : P x y) (fuel h k : ℕ) :
    P (cook R V x fuel h k) (cook R W y fuel h k) := by
  induction fuel generalizing h k with
  | zero => exact a
  | succ n ih =>
    simp only [cook]
    by_cases z : k = 0
    · simp only [if_pos z]
      exact a
    simp only [if_neg z]
    cases R.quote h k with
    | stop => exact a
    | draw =>
      apply p.sum
      intro i _
      exact p.scale _ _ _ (step i _ _ (ih h (k-i)))
    | split c =>
      by_cases stop : k ≤ c*h
      · simp only [if_pos stop]
        apply p.sum
        intro m _
        apply p.scale
        apply iterate (step h)
        by_cases done : k ≤ m*h
        · simp only [if_pos done]
          exact a
        · simp only [if_neg done]
          exact ih _ _
      · simp only [if_neg stop]
        exact a

theorem layer (p : Compatible P) (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (V W : Finset Wide.Ticket → NOp)
    (step : ∀ C x y, P x y → P (V C x) (W C y))
    {x y : Tickets} (a : P x y) (l : List (Fin 4)) :
    P (iLayer J due rule n M V x l) (iLayer J due rule n M W y l) := by
  induction l with
  | nil => exact a
  | cons i l ih =>
    rw [iLayer,iLayer]
    exact p.cooked _ _ _ (fun _ => step _) ih _ _ _

end Compatible

theorem PreservesAdd.layer (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (V : Finset Wide.Ticket → NOp)
    (hv : ∀ C, PreservesAdd (V C)) (l : List (Fin 4)) :
    PreservesAdd (fun x => iLayer J due rule n M V x l) := by
  intro x y
  change iLayer J due rule n M V (x+y) l =
    iLayer J due rule n M V x l + iLayer J due rule n M V y l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [iLayer,ih]
    exact PreservesAdd.cooked _ _ (fun _ => hv _) _ _ _ _ _

#print axioms Compatible.iterate
#print axioms Compatible.cooked
#print axioms Compatible.layer
#print axioms PreservesAdd.layer
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
