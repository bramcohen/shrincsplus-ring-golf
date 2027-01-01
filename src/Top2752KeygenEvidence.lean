import Top2752KeygenTie
import Assembly2752
import Images2752

/-!
# KeyEvidence for images2752 from the keygen tie

Status: builds a complete `KeyEvidence images2752 Pair` from a family of `KeygenTie.Tie sk`
that share one budget, the step fits and the cycle fit; not shown: any field of `Tie`.

Statement (`keyEvidenceOfTie`).
* `plan := KeygenTie.plan` (the scan root, narrowed to the machine pair).
* `budget := b`, where `KeygenTie.budgetOf (T sk) = b` for every `sk`.
* `path` is `KeygenTie.path_of_tie`, rewritten along that equation.
* `table` is the footprint of the tree and `covers` is reflexivity.
* `cost` is the right side of `Keygen.Local.budget_iff`, whose left side is
  `KeygenTie.keygen_moment_of_tie`.
-/

namespace Alias29.U2752.KeygenTie
open ShrincsGolf OracleComp
open Alias29.Contest (footprint)
set_option autoImplicit false

/-- The installed keygen path at the shared budget. -/
theorem path_of_tie_at {b : Keygen.Budget} {sk : SecretKey} (T : Tie sk) (same : budgetOf T = b)
    (hm : T.mL + (T.mP + (T.mK + T.mR)) ≤
      130 * (T.BL + T.BP + T.BR) + (T.XL + T.XP + T.XR + T.XK)) :
    Keygen.Local images2752 b plan sk := by
  subst same
  exact path_of_tie_for SignerLog.image T hm

/-- The key evidence from a family of ties with one budget. -/
noncomputable def keyEvidenceOfTie (b : Keygen.Budget) (T : ∀ sk, Tie sk)
    (same : ∀ sk, budgetOf (T sk) = b)
    (hm : ∀ sk, (T sk).mL + ((T sk).mP + ((T sk).mK + (T sk).mR)) ≤
      130 * ((T sk).BL + (T sk).BP + (T sk).BR) +
        ((T sk).XL + (T sk).XP + (T sk).XR + (T sk).XK))
    (fits : b.bound < CYCLE_LIMIT) :
    KeyEvidence images2752 Keygen.RootPackets.Pair where
  plan := plan
  budget := b
  fits := fits
  path := fun sk => path_of_tie_at (T sk) (same sk) (hm sk)
  table := fun sk => footprint (liftM (plan.tree sk) : OracleComp World _)
  covers := fun _ => Finset.Subset.refl _
  cost := fun sk =>
    ((path_of_tie_at (T sk) (same sk) (hm sk)).budget_iff fits _ (Finset.Subset.refl _)).mp
      (by
        have := keygen_moment_of_tie (T sk) (hm sk) (by rw [same sk]; exact fits)
        exact this)

#print axioms path_of_tie_at
#print axioms keyEvidenceOfTie

end Alias29.U2752.KeygenTie
