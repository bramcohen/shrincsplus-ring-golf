import RootEarlyDraw
namespace Short2755.Primary.RootGame.Counter92
open Finset ShrincsGolfCandidate.CodeW OracleComp OracleSpec OracleComp.EvalDist
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def selectOn {A : Type} (s : Finset A) (h : s.Nonempty) : ProbComp ↥s :=
  letI : Nonempty ↥s := by obtain ⟨x,hx⟩ := h; exact ⟨⟨x,hx⟩⟩
  uniform ↥s

theorem selectOn_mean {A : Type} (s : Finset A) (h : s.Nonempty)
    (f : A → ℚ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    expectedValue (selectOn s h) (fun x => ENNReal.ofReal (f x.val : ℝ)) =
      ENNReal.ofReal ((𝔼 x ∈ s, f x : ℚ):ℝ) := by
  letI : Nonempty ↥s := by obtain ⟨x,hx⟩ := h; exact ⟨⟨x,hx⟩⟩
  rw [selectOn,uniformMean (fun x : ↥s => f x.val) (fun x => hf x.val x.property)]
  unfold umean
  rw [expect_eq_sum_div_card,Fintype.card_coe,← sum_attach s f]
  rfl

theorem selectOn_bind {A B : Type} (s : Finset A) (h : s.Nonempty)
    (next : ↥s → ProbComp B) (pay : B → ℝ≥0∞)
    (f : A → ℚ) (hf : ∀ x ∈ s, 0 ≤ f x)
    (step : ∀ x, expectedValue (next x) pay = ENNReal.ofReal (f x.val : ℝ)) :
    expectedValue (selectOn s h >>= next) pay = ENNReal.ofReal ((𝔼 x ∈ s, f x : ℚ):ℝ) := by
  rw [expectedValue_bind,← selectOn_mean s h f hf]
  exact congrArg (expectedValue _) (funext step)
#print axioms selectOn_bind
end
end Short2755.Primary.RootGame.Counter92
