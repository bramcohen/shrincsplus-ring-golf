import Uniform2754FinalDraw21
namespace Short2755.Primary.RootGame.Counter92
open Finset OracleComp OracleSpec OracleComp.EvalDist
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {A B C : Type} [Fintype A] [DecidableEq B] (f : A → B)

theorem matched (u : ↥(univ.image f)) :
    (univ.filter fun x => f x = u.val).Nonempty := by
  obtain ⟨x,hx,e⟩ := mem_image.mp u.property
  exact ⟨x,mem_filter.mpr ⟨hx,e⟩⟩

def redraw (h : (univ.image f).Nonempty) (next : A → ProbComp C) :=
  selectOn (univ.image f) h >>= fun u =>
    selectOn _ (matched f u) >>= fun x => next x.val

theorem redraw_mean (h : (univ.image f).Nonempty) (next : A → ProbComp C)
    (pay : C → ℝ≥0∞) (v : A → ℚ) (nn : ∀ a, 0 ≤ v a)
    (step : ∀ a, expectedValue (next a) pay = ENNReal.ofReal (v a : ℝ)) :
    expectedValue (redraw f h next) pay =
      ENNReal.ofReal ((𝔼 u ∈ univ.image f, 𝔼 x ∈ univ.filter (fun x => f x = u), v x : ℚ) : ℝ) := by
  unfold redraw
  apply selectOn_bind
  · intro u _
    exact expect_nonneg fun x _ => nn x
  intro u
  exact selectOn_bind _ (matched f u) _ pay v (fun x _ => nn x) (fun x => step x.val)
#print axioms redraw_mean
end
end Short2755.Primary.RootGame.Counter92
