import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Embedding.Basic

/-! Split a 256-bit answer table at a family of distinct addresses.
Used by both the signing loop and the tree joins. -/

open scoped Classical
namespace Alias29.Contest
noncomputable section

variable {X I : Type}

/-- The rest of a table after reserving an injective family of queries. -/
abbrev Outside (q : I ↪ X) := {x : X // x ∉ Set.range q} → BitVec 256

def splitQueries (q : I ↪ X) :
    (X → BitVec 256) ≃ Outside q × (I → BitVec 256) :=
  (Equiv.piEquivPiSubtypeProd (fun x => x ∈ Set.range q) (fun _ => BitVec 256)).trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _)
      ((Equiv.ofInjective q q.injective).symm.arrowCongr (Equiv.refl _))))

theorem splitQueries_apply (q : I ↪ X) (g : X → BitVec 256) :
    splitQueries q g = (fun x => g x.val, fun i => g (q i)) := rfl

end
end Alias29.Contest
