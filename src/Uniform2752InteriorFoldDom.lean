import Uniform2752InteriorFoldCases
import Uniform2752InteriorFoldSum

/-!
# Domination by one chosen case

InteriorFold plan §3 (`docs/reduction/Uniform2754WorkerThreeInteriorFoldPlan.md`): the premise
`dom` of `joint_of_schedules` asks that on `D ∧ A` the case schedules sum to at least one.  The
branches are representations and may overlap; it suffices to name, for each draw in `D ∧ A`, one
case of `cases k q` whose schedule is at least one there, the others being nonnegative
(`dom_of_choice`).  This reduction is the same for every schedule.

The date of the case is the unique first failure (`deepDate`, `deepDate_spec`), and the
membership lemmas place `(b, e, j)` in `cases k q` (`mem_other`, `mem_triple`, `last_mem`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold

/-- `dom` from one chosen case per draw. -/
theorem dom_of_choice (k : Fin 3) (q : ℕ)
    (sched : Bool × ℕ × ℕ → Bucket q → Ticket → ℚ)
    (pos : ∀ c ∈ cases k q, ∀ a r, 0 ≤ sched c a r)
    (P : Bucket q → Ticket → Prop)
    (choice : Bucket q → Ticket → Bool × ℕ × ℕ)
    (mem : ∀ a r, P a r → choice a r ∈ cases k q)
    (one : ∀ a r, P a r → 1 ≤ sched (choice a r) a r) :
    ∀ a r, P a r → 1 ≤ ∑ c ∈ cases k q, sched c a r := by
  intro a r h
  exact (one a r h).trans (single_le_sum (fun c hc => pos c hc a r) (mem a r h))

theorem limit_mem {q e : ℕ} (h : e ∈ limits q) : e ∈ (limits q).toFinset := List.mem_toFinset.mpr h

/-- The load itself is always a limit. -/
theorem last_mem (q : ℕ) : q ∈ limits q := by
  unfold limits
  exact List.mem_append_right _ (List.mem_singleton_self q)

theorem mem_other {k : Fin 3} {q e j : ℕ} (he : e ∈ limits q) (h1 : 1 ≤ j) (h2 : j ≤ 27) :
    (false, e, j) ∈ cases k q := by
  unfold cases
  rw [mem_disjUnion]
  right
  unfold otherCases
  rw [mem_map]
  exact ⟨(e, j), mem_product.mpr ⟨limit_mem he, mem_Ico.mpr ⟨h1, by omega⟩⟩, rfl⟩

theorem mem_triple {k : Fin 3} {q e j : ℕ} (he : e ∈ limits q) (h1 : 5 - k.val ≤ j)
    (h2 : j ≤ 27) : (true, e, j) ∈ cases k q := by
  unfold cases
  rw [mem_disjUnion]
  left
  unfold tripleCases
  rw [mem_map]
  exact ⟨(e, j), mem_product.mpr ⟨limit_mem he, mem_Ico.mpr ⟨h1, by omega⟩⟩, rfl⟩

/-- The first failure date of a draw in `D` (zero off `D`). -/
def deepDate (k : Fin 3) {n : ℕ} (a : Bucket n) (r : Ticket) : ℕ :=
  if h : interiorD k n a r then Nat.find h else 0

theorem deepDate_spec (k : Fin 3) {n : ℕ} (a : Bucket n) (r : Ticket) (h : interiorD k n a r) :
    1 ≤ deepDate k a r ∧ deepDate k a r ≤ 27 ∧ deepAt (deepDate k a r) k n a r := by
  unfold deepDate
  rw [dif_pos h]
  exact Nat.find_spec h

/-- The date is the unique failure: any `deepAt j` names it. -/
theorem deepDate_eq (k : Fin 3) {n : ℕ} (a : Bucket n) (r : Ticket) {j : ℕ}
    (h : interiorD k n a r) (hj : deepAt j k n a r) : deepDate k a r = j :=
  firstUnique _ _ (deepDate_spec k a r h).2.2.2 hj.2

/-- The plain case of a draw in `D`: the other branch at the last limit and its date. -/
theorem plain_mem (k : Fin 3) {n : ℕ} (a : Bucket n) (r : Ticket) (h : interiorD k n a r) :
    (false, n, deepDate k a r) ∈ cases k n :=
  mem_other (last_mem n) (deepDate_spec k a r h).1 (deepDate_spec k a r h).2.1

#print axioms dom_of_choice
#print axioms deepDate_eq
#print axioms plain_mem

end InteriorFold
end
end Short2755.Primary.RootGame.Alias29.Reentry
