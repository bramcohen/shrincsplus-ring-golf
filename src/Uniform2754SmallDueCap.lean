import Uniform2754SmallDueTicket
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Finset Contacts Paths History2754Arrival
open Partial.Flex.Wide.History2754 Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount
open Ordinary2754.Triple.Seam.PhysicalSum.Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]
variable {q u k : ℕ} {g : Fin q → Status} {w : Window} {p : Pick (Fin q)}
variable {C : RowCost (Fin q)} {l m : Mask} {V : EndQuote}

def CoversEnd (u k : ℕ) (C : RowCost H) (g : H → Status) (p : Pick H) (l m : Mask) (V : EndQuote) :=
  ∀ x : Bits 4, ∀ a : Labeling l H, ∀ y : Choices g u 7 (stencil 7 x) (role a),
    p = pickBand g (picked y) →
    count g (picked y) < k+l.card*2 →
    lastKept u k C m g (picked y) ≤ V (tagOf l (picked y)) (stays (picked y))

theorem majorize (x : Bits 4) (nn : ∀ i j, 0 ≤ V i j)
    (pay : CoversEnd u k C g p l m V) :
    max 0 (quoted u k C g l m x p) ≤ orientedEnd g u l m p V x := by
  unfold quoted orientedEnd base
  apply max_le
  · apply div_nonneg _ (by positivity)
    refine sum_nonneg fun a _ => sum_nonneg fun y _ => sum_nonneg fun z _ => ?_
    dsimp only
    split
    · refine mul_nonneg (prod_nonneg fun j _ => ?_) (mul_nonneg (nonnegAvg _) (nn _ _))
      unfold basePrice;split <;> positivity
    exact le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun a _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  dsimp only
  split
  · rename_i e
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => ?_)
    · unfold History2754Arrival.kept
      split
      · rename_i t
        exact mul_le_mul_of_nonneg_left (pay x a y e t) (nonnegAvg _)
      exact mul_nonneg (nonnegAvg _) (nn _ _)
    unfold basePrice;split <;> positivity
  exact le_rfl
#print axioms majorize
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
