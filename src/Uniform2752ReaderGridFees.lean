import Uniform2752ReaderStepFees

/-! Express the three live comparisons on the same product as the path bound.
The account can have a different presentation at the caller. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset Outer.Joint.ExtMeterB
open InputBill (low mid high)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {Ω R S : Type} [Fintype Ω] [Fintype R] [Fintype S]

def GridFees (γ : ℚ) (x : Ω → R → S → Account) : Prop :=
  ((∑ o, ∑ r, ∑ s, (x o r s).D0) ≤ ∑ o, ∑ r, ∑ s, (x o r s).H0) ∧
  ((∑ o, ∑ r, ∑ s, (x o r s).M) ≤ γ * ∑ o, ∑ r, ∑ s, (x o r s).Z) ∧
  ((∑ o, ∑ r, ∑ s, (x o r s).A) ≤ ∑ o, ∑ r, ∑ s, (x o r s).Hu)

theorem grid_fees {sz : ShrincsGolf.Sizes} {K : Type} {n : ℕ}
    (γ : ℚ) (x : Ω → R → S → Account) (live : Ω × R × S → Prop)
    (b : Ω × R × S → Fin n → Bid) (hit : Ω × R × S → ℕ → Prop)
    (v : Ω × R × S → Fin n → Snapshot sz K)
    (same : ∀ w, kept live b hit v w = x w.1 w.2.1 w.2.2)
    (lo : StepBound live b hit low Bid.lowFee)
    (mi : StepBound live b hit mid (fun z => if mid z then γ else 0))
    (hi : StepBound live b hit high Bid.highFee) :
    GridFees γ x := by
  have h := And.intro (low_sum live b hit v lo)
    (And.intro (middle_sum live b hit v γ mi) (high_sum live b hit v hi))
  simpa only [GridFees, same, Fintype.sum_prod_type] using h

end
end Uniform2754.Compiler.Tape.ReaderService.Account
