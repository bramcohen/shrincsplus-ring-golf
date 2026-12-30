import Uniform2752ReaderDeepBid
import Uniform2752ReaderInputLaw

/-! The deep fee is indexed by the output location. Identify the
projection actually tested at its first missing operand. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Answer)
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open ShrincsGolf
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

def deepOperand (μ : Loc) (w : Answer) : Lab :=
  if μ.2.1.val = 45 ∧ μ.2.2.2.val = 35 then Bottom.firstWord w
  else SitePlan.outputLabel μ w

def deepTest (l : Loc) (y : Lab) : WordTest :=
  if l.2.1.val = 45 ∧ l.2.2.2.val = 34 then .guard y.val
  else if l.2.1.val = 45 ∧ l.2.2.2.val = 33 then .below y.val
  else .ordinary y.val

theorem deepTest_price (l : Loc) (y : Lab) :
    (deepTest l y).price = SitePlan.deepPrice l := by
  unfold deepTest SitePlan.deepPrice
  split_ifs <;> rfl

variable {sz : Sizes} {K : Type} (Δ : Deep sz K)

theorem miss_position {es : History sz} {c : DCell} {μ : Loc} {y : Lab}
    (h : miss Δ es c = some (μ,y)) :
    (μ.2.1 = c.1.2.1 ∧ μ.2.2.2.val = c.1.2.2.2.val + 1) ∨
      (c.1.2.1.val < 45 ∧ μ.2.2.2.val = 0) := by
  unfold miss at h
  split at h
  · next v hv =>
    split at h
    · cases h
    cases h
    unfold kind at hv
    split_ifs at hv
    cases hv
    exact .inl ⟨rfl,rfl⟩
  · next a b hab =>
    unfold kind at hab
    split_ifs at hab
    cases hab
    split at h
    · cases h
      exact .inr ⟨by omega,rfl⟩
    split at h
    · cases h
      exact .inr ⟨by omega,rfl⟩
    · cases h
  · cases h

theorem miss_test {es : History sz} {c : DCell} {μ : Loc} {y : Lab}
    (h : miss Δ es c = some (μ,y)) (w : Answer) (read : deepOperand μ w = y) :
    (deepTest c.1 y).matchesAt w := by
  have pos := miss_position Δ h
  have rel : (μ.2.1.val = c.1.2.1.val ∧ μ.2.2.2.val = c.1.2.2.2.val + 1) ∨
      (c.1.2.1.val < 45 ∧ μ.2.2.2.val = 0) :=
    pos.imp_left fun a => ⟨congrArg Subtype.val a.1,a.2⟩
  have guardEq : (μ.2.1.val = 45 ∧ μ.2.2.2.val = 35) ↔
      (c.1.2.1.val = 45 ∧ c.1.2.2.2.val = 34) := by clear read; omega
  have belowEq : (μ.2.1.val = 45 ∧ μ.2.2.2.val = 34) ↔
      (c.1.2.1.val = 45 ∧ c.1.2.2.2.val = 33) := by clear read; omega
  simp only [deepOperand, SitePlan.outputLabel, guardEq, belowEq] at read
  unfold deepTest
  split_ifs at read ⊢ <;> exact congrArg Fin.val read

theorem deep_law {W : Type} (s : Finset W) (event : W → Prop)
    {es : History sz} {c : DCell} {μ : Loc} {y : Lab}
    (h : miss Δ es c = some (μ,y))
    (obs : W → Answer) (law : UniformOn s obs)
    (cover : ∀ v ∈ s, event v → deepOperand μ (obs v) = y) :
    InputLaw s event (SitePlan.deepPrice c.1) := by
  rw [← deepTest_price c.1 y]
  exact .word _ obs law fun v hv e => miss_test Δ h (obs v) (cover v hv e)

end
end Uniform2754.Compiler.Tape.ReaderService.Account
