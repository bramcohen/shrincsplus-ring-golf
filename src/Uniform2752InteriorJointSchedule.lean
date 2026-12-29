import Uniform2752InteriorJointPaths
import Uniform2752InteriorBandSchedule
import Uniform2752InteriorFoldSum
import Uniform2752InteriorFoldHelpers

/-! The path families of the interior joint closure as band path schedules,
and the cover premise of `Bands.joint_of_paths` from the four factor bounds
on each draw of the interior event. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold.Joint

variable {k : Fin 3} {q : ℕ}

/-- A family as a path schedule over all descriptions. -/
def Family.toPaths (F : Family k q) : Bands.PathsAt (Desc k q) k q where
  paths := univ
  key := descKey
  mass := F.mass
  pos := fun x _ a r => F.mass_nonneg x a r
  valid := fun x _ a r h => F.valid' x a r h

/-- The four factor bounds at every draw of the family's event. -/
def Family.Pays (F : Family k q) : Prop :=
  ∀ a r, F.E a r →
    (1 ≤ ∑ x, (F.data a r).g1 x) ∧ (∀ t, 1 ≤ ∑ x, (F.data a r).g2 t x) ∧
      (∀ s, 1 ≤ ∑ x, (F.data a r).g3 s x) ∧ (1 ≤ ∑ x, (F.data a r).g4 x)

/-- The cover premise of `Bands.joint_of_paths`. -/
theorem covers (F : ∀ k q, Family k q) (pays : ∀ k q, (F k q).Pays)
    (event : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r → (F k (i.val+1)).E a r) :
    ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
        1 ≤ ∑ x ∈ ((F k (i.val+1)).toPaths).paths, ((F k (i.val+1)).toPaths).mass x a r := by
  intro k i hi a r hD hA
  have e := event k i hi a r hD hA
  obtain ⟨o1, o2, o3, o4⟩ := pays k (i.val+1) a r e
  exact (F k (i.val+1)).cover e o1 o2 o3 o4

#print axioms covers
end InteriorFold.Joint
end
end Short2755.Primary.RootGame.Alias29.Reentry
