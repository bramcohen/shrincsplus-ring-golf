import Uniform2754ChainWarmProofTraceLight
import Mathlib.Tactic.SplitIfs

/-!
UNTESTED draft (not built by the author).

Entrywise monotonicity in the occupancy `W` of the pieces of one stream-machine stage:
`accumulate`, `foldAge`, `eligible`, `gross`.  With `clip_le` this gives: a
bigger (or unrounded) occupancy can only give bigger folded weights and bigger gross totals.
-/

namespace WarmCore.Intake.Light

open WarmCore.Token WarmCore.Intake

theorem accumulate_mono {f g : Nat → Nat} (n : Nat) (h : ∀ j, j < n → f j ≤ g j) :
    accumulate f n ≤ accumulate g n := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    simp only [accumulate]
    exact Nat.add_le_add (ih fun j hj => h j (by omega)) (h n (by omega))

#print axioms accumulate_mono

theorem foldAge_mono (W W' : Occupancy)
    (hW : ∀ k i g c F G C, W k i g c F G C ≤ W' k i g c F G C)
    (q a b R k i g F G : Nat) :
    foldAge W q a b R k i g F G ≤ foldAge W' q a b R k i g F G := by
  unfold foldAge
  apply accumulate_mono
  intro c _
  apply accumulate_mono
  intro C _
  exact Nat.mul_le_mul (hW _ _ _ _ _ _ _) (Nat.le_refl _)

#print axioms foldAge_mono

theorem eligible_mono (W W' : Occupancy)
    (hW : ∀ k i g c F G C, W k i g c F G C ≤ W' k i g c F G C)
    (k i g c F G C : Nat) :
    eligible W k i g c F G C ≤ eligible W' k i g c F G C := by
  unfold eligible
  split_ifs
  · exact Nat.le_refl _
  · exact hW _ _ _ _ _ _ _

#print axioms eligible_mono

theorem gross_mono (W W' : Occupancy)
    (hW : ∀ k i g c F G C, W k i g c F G C ≤ W' k i g c F G C) (q k : Nat) :
    gross W q k ≤ gross W' q k := by
  unfold gross
  apply accumulate_mono; intro i _
  apply accumulate_mono; intro g _
  apply accumulate_mono; intro c _
  apply accumulate_mono; intro F _
  apply accumulate_mono; intro G _
  apply accumulate_mono; intro C _
  exact hW _ _ _ _ _ _ _

#print axioms gross_mono

end WarmCore.Intake.Light
