import Uniform2752ReaderGridFees

/-! A usable exterior determines one walk, before either secret half
is selected. Extend the account by zero and repeat it over the key grid. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset Outer.Joint.ExtMeterB
open InputBill (low mid high)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {Ω : Type} (Us : Ω → Prop) (x : {o // Us o} → Account)

def exterior (o : Ω) := if h : Us o then x ⟨o,h⟩ else blank

theorem exterior_on (o : {o // Us o}) : exterior Us x o.val = x o := by
  rw [exterior, dif_pos o.property]

theorem exterior_nn (nn : ∀ o, (x o).Nonnegative) (o : Ω) :
    (exterior Us x o).Nonnegative := by
  unfold exterior
  split
  · exact nn _
  · exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

variable [Fintype Ω] (R S : Type) [Fintype R] [Fintype S]

theorem exterior_total (f : Account → ℚ) (zero : f blank = 0) :
    (∑ o, ∑ _ : R, ∑ _ : S, f (exterior Us x o)) =
    ((Fintype.card R : ℚ) * Fintype.card S) * ∑ o, f (x o) := by
  rw [← Fintype.sum_subtype_add_sum_subtype Us, mul_sum]
  have off (o : {o // ¬ Us o}) : f (exterior Us x o.val) = 0 := by
    rw [exterior, dif_neg o.property, zero]
  simp only [off, sum_const_zero, add_zero, exterior_on, sum_const, card_univ,
    nsmul_eq_mul, mul_assoc]

theorem exterior_fees {sz : ShrincsGolf.Sizes} {K : Type} {n : ℕ}
    (γ : ℚ) (b : {o // Us o} → Fin n → Bid) (hit : {o // Us o} → ℕ → Prop)
    (v : {o // Us o} → Fin n → Snapshot sz K)
    (same : ∀ o, kept (fun _ => True) b hit v o = x o)
    (lo : StepBound (fun _ => True) b hit low Bid.lowFee)
    (mi : StepBound (fun _ => True) b hit mid (fun z => if mid z then γ else 0))
    (hi : StepBound (fun _ => True) b hit high Bid.highFee) :
    GridFees γ (fun o (_ : R) (_ : S) => exterior Us x o) := by
  have dl := low_sum _ b hit v lo
  have dm := middle_sum _ b hit v γ mi
  have dh := high_sum _ b hit v hi
  simp only [same] at dl dm dh
  have hn : 0 ≤ (Fintype.card R : ℚ) * Fintype.card S := by positivity
  unfold GridFees
  rw [exterior_total Us x R S D0 rfl, exterior_total Us x R S H0 rfl,
      exterior_total Us x R S M rfl, exterior_total Us x R S Z rfl,
      exterior_total Us x R S A rfl, exterior_total Us x R S Hu rfl,
      mul_left_comm γ]
  exact ⟨mul_le_mul_of_nonneg_left dl hn, mul_le_mul_of_nonneg_left dm hn,
    mul_le_mul_of_nonneg_left dh hn⟩

end
end Uniform2754.Compiler.Tape.ReaderService.Account
