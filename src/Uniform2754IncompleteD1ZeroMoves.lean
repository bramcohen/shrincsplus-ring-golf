import Uniform2754LatePrefixRationalForward

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

/-- Zero-weight activations occur before the first reachable distance.
They need a destination label but no successor row in the table. -/
theorem sparseEnvelope {β : Type} [DecidableEq β] (H : Finset β)
    (price : Price) (r : Row) (t : ℕ) (xs : List State) (ys : β → List State)
    (assign : State → β) (f : State → ℚ) (W : β → ℚ)
    (hw : ∀ h ∈ H, 0 ≤ W h)
    (covered : ∀ s ∈ xs, ∀ d ∈ expand r t s,
      let y := target r t (s.reset r t) d.1 d.2
      assign y ∈ H ∧ (d.2.weight ≠ 0 → y ∈ ys (assign y)))
    (bound : ∀ s ∈ xs, ∀ h ∈ H, Frame.classWeight price r t s assign h ≤ W h) :
    Frame.envelope xs (step price r t f) ≤ ∑ h ∈ H, W h * Frame.envelope (ys h) f := by
  refine Frame.envelope_le _ _ _ (sum_nonneg fun h hh =>
    mul_nonneg (hw h hh) (Frame.envelope_nn _ _)) ?_
  intro s hs
  let v := fun h => Frame.envelope (ys h) f
  let clipped := fun y => min (f y) (v (assign y))
  have eq : step price r t f s = step price r t clipped s := by
    unfold step
    apply congrArg List.sum
    apply List.map_congr_left
    intro d hd
    by_cases zero : d.2.weight = 0
    · simp only [stepValue,amount,zero,Nat.cast_zero,zero_div,zero_mul]
    have le := Frame.le_envelope ((covered s hs d hd).2 zero) f
    simp only [stepValue,clipped,v,min_eq_left le]
  rw [eq]
  refine Frame.step_le_classWeight H price r t s assign clipped v W
    (fun _ _ => Frame.envelope_nn _ _) ?_ (bound s hs)
  exact fun d hd => ⟨(covered s hs d hd).1,min_le_right _ _⟩

#print axioms sparseEnvelope
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
