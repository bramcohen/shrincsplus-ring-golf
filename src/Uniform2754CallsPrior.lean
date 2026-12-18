import Uniform2754CallsLocal

/-! Bound a fresh visit after weighting by prior observations. This
includes histories of probability zero without normalizing or dividing
by the probability of reaching a history. -/
namespace Uniform2754.Calls.Wire
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 440000

variable {w : Width} {p : Place} {x : Draw → Bases} {r : Draw → Request}
    {mass : Draw → ℝ} {visit : Draw → Visit w} {fail : Draw → Bool}

structure History (w : Width) (p : Place) (x : Draw → Bases) (r : Draw → Request)
    (mass : Draw → ℝ) (visit : Draw → Visit w) (fail : Draw → Bool) : Prop where
  nonneg : ∀ h, 0 ≤ mass h
  stable : Outside w p mass
  base : Outside w p x
  request : Outside w p r
  work : ∀ h, mass h ≠ 0 → ¬ exception w p (x h) h →
    (visit h).work ≤ (examined w p (x h) (r h) h).work
  loss : ∀ h, mass h ≠ 0 → ¬ exception w p (x h) h →
    fail h → rejected w p (x h) (r h) h

variable (c : History w p x r mass visit fail)

include c in
theorem History.fresh (h : Draw) (hm : mass h ≠ 0) :
    Follows w p (x h) (r h) (visit ∘ newDraw w p h) (fail ∘ newDraw w p h) := by
  have a (g : Draw) : mass (newDraw w p h g) ≠ 0 := by rw [c.stable h g]; exact hm
  have b (g : Draw) (e : ¬ exception w p (x h) g) :
      ¬ exception w p (x (newDraw w p h g)) (newDraw w p h g) := by
    rw [c.base h g,new_exception]
    exact e
  constructor
  · intro g e
    have z := c.work _ (a g) (b g e)
    rw [c.base h g,c.request h g,examined,new_tape] at z
    exact z
  · intro g e f
    have z := c.loss _ (a g) (b g e) f
    rw [c.base h g,c.request h g,rejected,new_tape] at z
    exact z

def payment (v : Visit w) (extra : ℕ) (lost : Bool) (s u : ℝ) :=
  if lost then R ^ (v.calls + extra + Alt131.sibC 0) * u
  else R ^ (v.calls + extra) * s

include c in
theorem History.charge (extra : Draw → ℕ) (he : ∀ h, mass h ≠ 0 → extra h ≤ Signing.reserve)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upperStages u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 h, mass h * payment (visit h) (extra h) (fail h) s u) ≤
      (𝔼 h, mass h) * ((Signing.z w.row * Signing.fresh u : ℚ) : ℝ) := by
  rw [resample (searchAt w p),expect_mul]
  refine expect_le_expect fun h _ => ?_
  change (𝔼 g, mass (newDraw w p h g) * payment (visit (newDraw w p h g))
    (extra (newDraw w p h g)) (fail (newDraw w p h g)) s u) ≤ _
  simp only [c.stable h,← mul_expect]
  by_cases m : mass h = 0
  · simp [m]
  have a (g : Draw) : extra (newDraw w p h g) ≤ Signing.reserve :=
    he _ (by rw [c.stable h g]; exact m)
  exact mul_le_mul_of_nonneg_left ((c.fresh h m).charge _ a hs hc hu) (c.nonneg h)

theorem adaptive (hx : Outside w p x) (hr : Outside w p r)
    (hm : Outside w p mass) (hn : ∀ h, 0 ≤ mass h) :
    History w p x r mass (fun h => billedVisit w p (x h) (r h) h)
      (fun h => billedFail w p (x h) (r h) h) where
  nonneg := hn
  stable := hm
  base := hx
  request := hr
  work h _ := (reference w p (x h) (r h)).work h
  loss h _ := (reference w p (x h) (r h)).loss h

#print axioms History.charge
#print axioms adaptive
end
end Uniform2754.Calls.Wire
