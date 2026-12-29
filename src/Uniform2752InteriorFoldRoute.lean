import Uniform2752InteriorFoldJoint
import Uniform2752InteriorFoldHelpers
import Uniform2752InteriorFoldDom

/-!
# The joint input at the concrete count limits

`joint_of_schedules` (`Uniform2752InteriorFoldJoint`) takes the event `A`, the helper sets
`B₁ … B₄`, their marginals `h₁ … h₄` and the cover of `¬A` as premises (InteriorFold plan §2).
`InteriorFold.Helpers` constructs all of them on the actual tickets. Here they are fixed, so the
joint input `totalCost exactRows ≤ 4271/2` (the `joint` premise of
`SecurityInputsNarrow.security_inputs_fold`, cap `J ≤ 2135.5`) rests only on the schedule
premises of §3: `sched`, `pos`, `dom` (on `D ∧ Helpers.A`) and `hX` (`joint_of_route`).
`joint_of_choice` takes `dom` in the form of `dom_of_choice`: one case per draw, with
schedule value at least one.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold

/-- The joint input with the §2 premises discharged by `Helpers`. -/
theorem joint_of_route
    (sched : (k : Fin 3) → (n : ℕ) → Bool × ℕ × ℕ → Bucket n → Ticket → ℚ)
    (pos : ∀ k n, ∀ c ∈ cases k n, ∀ a r, 0 ≤ sched k n c a r)
    (dom : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
        1 ≤ ∑ c ∈ cases k (i.val+1), sched k (i.val+1) c a r)
    (hX : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ c ∈ cases k (i.val+1),
      avg (fun a : Bucket (i.val+1) => avg (fun r : Ticket => sched k (i.val+1) c a r)) ≤
        caseX k (i.val+1) c / ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200)) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 :=
  joint_of_schedules Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover sched pos dom hX

/-- `joint_of_route` with `dom` from one chosen case per draw. -/
theorem joint_of_choice
    (sched : (k : Fin 3) → (n : ℕ) → Bool × ℕ × ℕ → Bucket n → Ticket → ℚ)
    (pos : ∀ k n, ∀ c ∈ cases k n, ∀ a r, 0 ≤ sched k n c a r)
    (choice : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Bool × ℕ × ℕ)
    (mem : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
        choice k (i.val+1) a r ∈ cases k (i.val+1))
    (one : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
        1 ≤ sched k (i.val+1) (choice k (i.val+1) a r) a r)
    (hX : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ c ∈ cases k (i.val+1),
      avg (fun a : Bucket (i.val+1) => avg (fun r : Ticket => sched k (i.val+1) c a r)) ≤
        caseX k (i.val+1) c / ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200)) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 :=
  joint_of_route sched pos (fun k i lo a r hD hA =>
    dom_of_choice k (i.val+1) (sched k (i.val+1)) (pos k (i.val+1))
      (fun a r => interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r)
      (choice k (i.val+1)) (fun a r h => mem k i lo a r h.1 h.2)
      (fun a r h => one k i lo a r h.1 h.2) a r ⟨hD, hA⟩) hX

#print axioms joint_of_route
#print axioms joint_of_choice

end InteriorFold
end
end Short2755.Primary.RootGame.Alias29.Reentry
