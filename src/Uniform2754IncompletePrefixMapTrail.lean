import Uniform2754IncompletePrefixOutline
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
variable {α β : Type} {g stop l r : ℤ} {xs : List α}

theorem mapTrail (D : Cover.Band α) (E : Cover.Band β) (f : α → β)
    (left : ∀ z, E.left (f z) = D.left z) (right : ∀ z, E.right (f z) = D.right z)
    (ok : ∀ z, D.allowed z → E.allowed (f z)) (tr : D.Trail g stop l r xs) :
    E.Trail g stop l r (xs.map f) := by
  induction tr with
  | done => exact .done
  | @take l r z zs reach prev trail ih =>
    rw [List.map_cons]
    refine .take ⟨ok z reach.1,?_,?_⟩ ?_ ?_
    · rw [left]
      exact reach.2.1
    · rw [right]
      exact reach.2.2
    · rw [left]
      exact prev
    rw [right]
    exact ih

#print axioms mapTrail
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
