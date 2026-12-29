import Uniform2752InteriorBandPositiveResponse
import Uniform2752InteriorBandScalarRow

/-! A missing right flag gives zero in the continuation. The advance
uses its nonnegative left child as a fallback in that case. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset Uniform2752InteriorBandValue Uniform2752InteriorBandTargets Boundary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

variable {X : Type} {p : Inputs} {b : ℕ} {B : BlockIn} {fi : FlagIn}

theorem side_bound {W : QFlags} (ok : Positive.flags W) (f n : ℕ) (m side : Bool) :
    component m (qat ((qlookup W ((2*f+side.toNat)%8)).getD []) n) ≤
      component m (readSide (children W f).1 (children W f).2 n side) := by
  cases side with
  | false => exact le_rfl
  | true =>
    have h := children_nonneg ok f n true
    cases e : qlookup W ((2*f+1)%8) with
    | none =>
      rw [show true.toNat = 1 from rfl,e]
      change component m (0,0) ≤ _
      cases m
      · exact h.1
      exact h.2
    | some v => simp [readSide,children,e]

def Inputs.flagsAt (p : Inputs) (b d : ℕ) :=
  if d = 0 then (p.stateAt b).1 else carried (p.stateAt b).2 d

theorem follows {W : QFlags} (ok : Positive.flags W) (f : ℕ) (a : ℕ → X → Address)
    (x : X) (side : Bool) (m : Bool)
    (ch : p.flagsAt (b+1) (a (b+1) x).change = W)
    (fl : (a (b+1) x).flag = (2*f+side.toNat)%8) :
    continuation p a m (b+1) x ≤ scale (b+1) (a (b+1) x).count * component m
      (readSide (children W f).1 (children W f).2 (index (b+1) (a (b+1) x).count) side) := by
  unfold continuation Inputs.responseAt
  apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
  unfold Inputs.flagsAt at ch
  simp only [Inputs.vector,ch,fl]
  exact side_bound ok _ _ _ _

#print axioms follows
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
