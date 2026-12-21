import Uniform2754IncompleteD1BranchCover

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j}

theorem modeCostNN (price : Price) (r : Row) (t : ℕ) (f : State → ℚ)
    (s : State) (split : Marks) (a mode : ℕ) (nn : ∀ s, 0 ≤ f s) :
    0 ≤ modeCost price r t f s split a mode := by
  unfold modeCost
  dsimp only
  split
  · exact le_rfl
  apply div_nonneg _ (modePositive _ _ _).le
  apply mul_nonneg _ (by norm_num)
  apply mul_nonneg (by positivity)
  apply List.sum_nonneg
  intro x hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (amount_nn _ _ _ _ _ _) (nn _)

theorem turnFeeNN (z : TurnCase n) (p : Option (WaitingPair n)) (discount : Bool) :
    0 ≤ z.fee p discount := by
  cases p <;> simp only [TurnCase.fee] <;> positivity

theorem caseBudgetNN (e : Frame.Exposure k t u) (price : Price) (z : TurnCase n)
    (h : 0 ≤ u.factor) (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) :
    0 ≤ caseBudget e price z f :=
  mul_nonneg h (mul_nonneg (mul_nonneg (probNN _) (probNN _))
    (mul_nonneg (turnFeeNN _ _ _) (modeCostNN _ _ _ _ _ _ _ _ nn)))

theorem positiveCase (e : Frame.Exposure k t u) (price : Price) (q : Tariff n j)
    (z : TurnCase n) (h : 0 ≤ u.factor) (V : Frame n j → Prop)
    (build : ∀ x y b, caseDemand e q z x y b →
      childCover t V (caseDemand e q z) (caseBudget e price z)) :
    childCover t V (caseDemand e q z) (caseBudget e price z) := by
  by_cases p : ∃ x y b, caseDemand e q z x y b
  · obtain ⟨x,y,b,hb⟩ := p
    exact build x y b hb
  exact childCover.empty (fun x y b hb => p ⟨x,y,b,hb⟩) (caseBudgetNN e price z h)

#print axioms positiveCase
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
