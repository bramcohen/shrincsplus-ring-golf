import Uniform2754HighSourceOrbitRankDelta
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
namespace Digits
variable {X U : Type} [Fintype X] [Fintype U]
    (D : Digits X) (u : U → ℚ) (T : U → Digits X)
abbrev Outcomes (X : Type) (k n : ℕ) := Population (Old X) (New X) k n

def mode (k n h : ℕ) (M : WordMask) (clean : Bool) :=
  if clean then D.packed k n h M else D.delta k n h M

def share {k n : ℕ} (h : ℕ) (M : WordMask) (clean : Bool) (b : Outcomes X k n) :=
  if clean=true ↔ clear M b.2 then
    (D.centered 0).rankReceipt (D.arrived ∅) h M b else 0

theorem modeEq (k n h : ℕ) (M : WordMask) (clean : Bool) :
    D.mode k n h M clean =
    (∑ b : Outcomes X k n,D.share h M clean b)/n.factorial := by
  cases clean
  · rw [mode,if_neg (by decide),deltaEq]
    apply congrArg (· / (n.factorial:ℚ))
    apply sum_congr rfl
    intro b _
    by_cases e : clear M b.2 <;> simp [share,e]
  rw [mode,if_pos rfl,exactPacked]
  apply congrArg (· / (n.factorial:ℚ))
  apply sum_congr rfl
  intro b _
  rw [restrictedReceipt]
  simp [share]

def meanMode (k n h : ℕ) (M : WordMask) (clean : Bool) :=
    ∑ i,u i*(T i).mode k n h M clean

theorem meanEq (k n h : ℕ) (M : WordMask) (clean : Bool) :
    meanMode u T k n h M clean =
    (∑ i,∑ b : Outcomes X k n,u i*(T i).share h M clean b)/n.factorial := by
  simp only [meanMode,modeEq,←mul_div_assoc,mul_sum,sum_div]
#print axioms modeEq
#print axioms meanEq
end Digits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
