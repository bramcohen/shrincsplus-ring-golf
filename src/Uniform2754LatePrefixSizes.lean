import Uniform2754LatePrefixCore

/-! The pending and direct join contributions to the next center
count are disjoint. New uses are charged by the fresh lane indicators. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n} {p : Bool → Fin n}

def freshAt (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ)
    (i : Fin n) := decide (i ∉ counted k x y tr t)

theorem single_added (z : Bool) (e : atTime tr t = some (.inl (i,z))) :
    (newUses tr t \ counted k x y tr t).card = (freshAt k x y tr t i).toNat := by
  rw [uses_single e]
  by_cases mem : i ∈ counted k x y tr t
  · simp [freshAt,mem,sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr mem)]
  · rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr mem)]
    simp [freshAt,mem]

theorem pair_added (h : Legal k x y tr) (e : atTime tr t = some (.inr p)) (a : Bool) :
    (newUses tr t \ counted k x y tr t).card =
      (freshAt k x y tr t (p a)).toNat + (freshAt k x y tr t (p (!a))).toNat := by
  have inj : Function.Injective p := by
    unfold atTime at e
    split at e
    · exact pair_injective h _ p e
    · cases e
  have diff : p a ≠ p (!a) := fun eq => (by cases a <;> decide : a ≠ !a) (inj eq)
  have eq : newUses tr t = insert (p a) {p (!a)} := by
    rw [(uses_pair e).1]
    ext i
    cases a <;> simp; grind
  rw [eq]
  let C := counted k x y tr t
  have part : insert (p a) {p (!a)} \ C =
      ({p a} \ C) ∪ ({p (!a)} \ C) := by ext; simp; tauto
  have size (i : Fin n) : ({i} \ C).card = (freshAt k x y tr t i).toNat := by
    by_cases mem : i ∈ C
    · rw [sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr mem)]
      simp [freshAt,show i ∈ counted k x y tr t from mem]
    · rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr mem)]
      simp [freshAt,show i ∉ counted k x y tr t from mem]
  rw [part,card_union_of_disjoint,size,size]
  exact Disjoint.mono sdiff_subset sdiff_subset (disjoint_singleton.mpr diff)

theorem center_next (h : Legal k x y tr) (t : ℕ) :
    (active k x y tr (t+1)).card =
      (survivors k x y tr t).card + (joins k x y t (waiting tr t)).card +
      (joins k x y t (singles tr t)).card := by
  have a : survivors k x y tr t ⊆ active k x y tr t := filter_subset _ _
  have b : joins k x y t (waiting tr t) ⊆ waiting tr t := filter_subset _ _
  have c : joins k x y t (singles tr t) ⊆ singles tr t := filter_subset _ _
  have off : Disjoint (singles tr t) (busy k x y tr t) := disjoint_left.mpr
    fun i hi => h.inactive (mem_union.mpr (.inl hi))
  rw [next_union,union_right_comm,card_union_of_disjoint,card_union_of_disjoint]
  · exact Disjoint.mono a b (busy_disjoint h t)
  · exact Disjoint.mono (union_subset_union a b) c off.symm

#print axioms center_next
#print axioms pair_added
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
