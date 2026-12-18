import Uniform2754HighSourceOrbitFloor
import Uniform2754HighSourceOrbitMatch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000
variable (k : Fin 3) (i : ℕ) {n : ℕ} (hn : 3 ≤ n) (hi : i<44)
    (y : Ticket) (x : Bucket 3)
theorem allowedShape (s : Shape) (active : 0 < marginal s k y i hn hi x) :
    floor k i ≤ 1 ∧ (s=.full ∨ floor k i=0) := by
  obtain ⟨b,m⟩ := observed s k y i hn hi x active
  have p := fixedInitial s k y i hn hi b x m
  constructor
  · by_contra! h
    exact emptyOne k y i (nextCutoff k i h) (x 1) (p 1)
  by_cases h : floor k i=0
  · exact Or.inr h
  have z := emptyZero k y i (cutoff k i h)
  cases s with
  | left => exact False.elim (z (x 0) 1024 (by decide) (by decide) (p 0))
  | right =>
    have e : right .right (firstFrame k y i) k (i+1) (x 2) := (p 2).1
    exact False.elim (z (x 2) (1024+Geometry.size 0) (by decide) (by decide) e)
  | full => exact Or.inl rfl

theorem emptyLoad (h : 1 < floor k i) : folded k i hn hi y x ≤ 0 := by
  have a (s : Shape) : marginal s k y i hn hi x ≤ 0 :=
    le_of_not_gt fun e => (not_le_of_gt h) (allowedShape k i hn hi y x s e).1
  exact add_nonpos (a .full) (add_nonpos (a .left) (a .right))

theorem fullOnly (h : floor k i≠0) : folded k i hn hi y x ≤ marginal .full k y i hn hi x := by
  have a (s : Shape) (m : s≠.full) : marginal s k y i hn hi x ≤ 0 :=
    le_of_not_gt fun e => h ((allowedShape k i hn hi y x s e).2.resolve_left m)
  exact add_le_of_nonpos_right (add_nonpos (a .left (by decide)) (a .right (by decide)))
#print axioms allowedShape
#print axioms fullOnly
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
