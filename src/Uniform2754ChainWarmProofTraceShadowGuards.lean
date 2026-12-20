import Uniform2754ChainWarmProofTraceShadowLive

namespace WarmCore.Intake.Shadow
open Token
set_option exponentiation.threshold 2048

/-- The clipped update never reads a joined row beyond 9. Replacing
unused rows with zero avoids requiring an encoder bound on their slots. -/
def shortCube (D : ℕ → Cube) (n l : ℕ) : Sheet :=
  if l ≤ 9 then D n l else fun _ _ => 0

namespace Stream
variable {S : Stream} {D : ℕ → Cube}

theorem Checked.short (H : S.Checked D) : S.Checked (shortCube D) where
  ratio := H.ratio
  root := H.root
  step := by
    intro n hn z
    rw [H.step n hn z]
    split
    · rfl
    next h =>
      have he : joined (shortCube D n) (z.k+z.i) = joined (D n) (z.k+z.i) := by
        funext u t
        simp only [joined, shortCube, if_pos (le_of_not_gt h)]
      simp only [Cell.get, Flow.trim, read, Flow.price, Flow.memo_eq, he]
  fit := H.fit
  enough := by
    intro n hn l i g F G hv hl
    have he : bounded (shortCube D n) l = bounded (D n) l := by
      funext u t
      simp only [bounded, shortCube, if_pos hl]
    unfold Flow.enough
    rw [he]
    exact H.enough n hn l i g F G hv hl

theorem checked_of_guards
    (ratio : ∀ n, S.a n ≤ S.b n)
    (root : S.W 0 = Flow.start S.digit S.u S.q S.early S.late)
    (step : ∀ n, n < 6 → ∀ z : Cell, z.get (S.W (n+1)) =
      if z.k+z.i > 9 then 0 else
        z.get (Flow.trim S.late (Flow.price (S.samples n) (joined (D n)))))
    (guards : ∀ n, n < 6 → (checkDomain S.q fun k i g F G =>
      decide (foldAge (S.W n) S.q (S.a n) (S.b n) 1 k i g F G < large) &&
      (decide (9 < k) || Flow.enough (S.samples n) (bounded (D n)) k i g F G)) = true) :
    S.Checked D := by
  refine ⟨ratio, root, step, ?_, ?_⟩
  · intro n hn k i g F G hv
    have h := (checkDomain_iff _ _).mp (guards n hn) k i g F G hv
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  · intro n hn k i g F G hv hl
    have h := (checkDomain_iff _ _).mp (guards n hn) k i g F G hv
    simpa [not_lt.mpr hl] using (Bool.and_eq_true_iff.mp h).2

#print axioms Checked.short
#print axioms checked_of_guards
end Stream
end WarmCore.Intake.Shadow
