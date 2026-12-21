import Uniform2754IncompleteD1FeeBalance

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j}
variable {F : Fin n → ℕ}

theorem onePrior (d : ℤ) : 1 ≤ priorFee d := by
  unfold priorFee
  split_ifs <;> decide

theorem oneReplace (h : ∀ i, 1 ≤ F i) (l : Fin n) {v : ℕ} (pos : 1 ≤ v) :
    ∀ i, 1 ≤ replaceFee F l v i := by
  intro i
  unfold replaceFee
  split <;> first | exact pos | exact h i

theorem oneBase (e : Frame.Exposure k t u) (z : TurnCase n) (pos : ∀ i, 1 ≤ F i) :
    ∀ i, 1 ≤ baseFees e z F i := by
  have clear (i) : 1 ≤ clearFees F e.activeSet i := by
    unfold clearFees
    split <;> first | exact le_rfl | exact pos i
  unfold baseFees
  cases e.waiting with
  | none => exact clear
  | some w =>
    have h : 1 ≤ innerFee w z := by
      unfold innerFee
      split <;> first | exact le_rfl | exact onePrior _
    have g : 1 ≤ outerFee w z (turnDiscount e) := by
      unfold outerFee
      split <;> first | exact le_rfl | exact onePrior _
    exact oneReplace (oneReplace clear w.inner h) w.outer g

theorem oneUpdated (e : Frame.Exposure k t u) (z : TurnCase n) (c : Choice n)
    (pos : ∀ i, 1 ≤ F i) : ∀ i, 1 ≤ updatedFees e z c F i := by
  have h := oneBase e z pos
  cases c with
  | idle => exact h
  | single l v f =>
    apply oneReplace h l
    unfold singleFee
    split <;> decide
  | pair l o => exact oneReplace (oneReplace h l (le_refl 1)) o (le_refl 1)

#print axioms oneUpdated
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
