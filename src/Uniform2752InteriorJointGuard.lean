import Uniform2752InteriorJointProduct
import Uniform2752InteriorFoldGuardMask

/-! The guard factor of the interior joint closure (InteriorJointClosure2752
sections 2.2 (6) and 2.3). Given the guard, a canonical witness set outside the
centres has at most four elements and minimal size, so its orders pay one. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint
open Finset Contacts Contacts.GuardMask
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {H : Type} [Fintype H] [DecidableEq H] (a : H → Contacts.End) (b : Contacts.End)

/-- The sets of non-centre witnesses that complete the guard with the centres `C`. -/
def guardSets (C : List H) : Finset (Finset H) :=
  univ.filter fun S => (∀ h ∈ S, h ∉ C) ∧ union a b (C ++ S.toList) = 15

/-- A witness set of least size, or the empty set if there is none. -/
def guardMin (C : List H) : Finset H :=
  if h : (guardSets a b C).Nonempty then ((guardSets a b C).exists_min_image card h).choose
  else ∅

theorem guardMin_spec {C : List H} (h : (guardSets a b C).Nonempty) :
    guardMin a b C ∈ guardSets a b C ∧ ∀ S ∈ guardSets a b C, (guardMin a b C).card ≤ S.card := by
  unfold guardMin
  rw [dif_pos h]
  exact ((guardSets a b C).exists_min_image card h).choose_spec

theorem union_perm {l l' : List H} (p : l.Perm l') : union a b l = union a b l' := by
  induction p with
  | nil => rfl
  | cons x _ ih => exact congrArg (mask (a x) b ||| ·) ih
  | swap x y l =>
    show mask (a y) b ||| (mask (a x) b ||| _) = mask (a x) b ||| (mask (a y) b ||| _)
    rw [← Nat.or_assoc, ← Nat.or_assoc, Nat.or_comm (mask (a y) b)]
  | trans _ _ h1 h2 => exact h1.trans h2

/-- With the guard, the canonical witness set completes it and has at most four elements. -/
theorem guardMin_card {C : List H} (g : Contacts.Guard a b) :
    guardMin a b C ∈ guardSets a b C ∧ (guardMin a b C).card ≤ 4 := by
  obtain ⟨l, len, nd, out, u⟩ := (guard_select a b C).mp g
  have mem : l.toFinset ∈ guardSets a b C := by
    refine mem_filter.mpr ⟨mem_univ _, fun h hh => out h (List.mem_toFinset.mp hh), ?_⟩
    rw [← u]
    exact union_perm a b (List.Perm.append_left C (List.toFinset_toList nd))
  have ne : (guardSets a b C).Nonempty := ⟨_, mem⟩
  obtain ⟨m, least⟩ := guardMin_spec a b ne
  exact ⟨m, (least _ mem).trans ((List.toFinset_card_of_nodup nd).le.trans len)⟩

/-- The guard factor: the orders of the canonical witness set pay at least one. -/
theorem guard_sum {C : List H} (g : Contacts.Guard a b) :
    1 ≤ ∑ x : InjTuple 4 H, orderMass (guardMin a b C) x :=
  order_sum _ (guardMin_card a b g).2

#print axioms guardMin_card
#print axioms guard_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint
