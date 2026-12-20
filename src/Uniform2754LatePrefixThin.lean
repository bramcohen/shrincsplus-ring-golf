import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A thinning step distinguishes the surviving subset of marked lanes.
Unmarked survivors are used only through their number.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset

variable {I M : Type} [DecidableEq I] [AddCommMonoid M]

omit [DecidableEq I] in
theorem countBySize (s : Finset I) (f : ℕ → M) :
    ∑ u ∈ s.powerset, f u.card =
      ∑ a ∈ range (s.card + 1), s.card.choose a • f a := by
  have maps : ∀ u ∈ s.powerset, u.card ∈ range (s.card + 1) := fun u hu =>
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hu)))
  rw [←sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun a _ => ?_
  have eq : s.powerset.filter (fun u => u.card = a) = powersetCard a s := by
    ext u
    simp only [mem_filter, mem_powerset, mem_powersetCard]
  rw [eq]
  calc
    _ = ∑ _u ∈ powersetCard a s, f a :=
      sum_congr rfl fun u hu => congrArg f (mem_powersetCard.mp hu).2
    _ = _ := by rw [sum_const, card_powersetCard]

theorem thinMarked (active marked : Finset I) (sub : marked ⊆ active)
    (f : Finset I → ℕ → M) :
    ∑ s ∈ active.powerset, f (s ∩ marked) (s \ marked).card =
      ∑ t ∈ marked.powerset, ∑ a ∈ range (active.card - marked.card + 1),
        (active.card - marked.card).choose a • f t a := by
  have maps : ∀ s ∈ active.powerset, s ∩ marked ∈ marked.powerset :=
    fun _ _ => mem_powerset.mpr inter_subset_right
  rw [←sum_fiberwise_of_maps_to maps, ←card_sdiff_of_subset sub]
  refine sum_congr rfl fun t ht => ?_
  have tm := mem_powerset.mp ht
  rw [←countBySize]
  have parts (u : Finset I) (hu : u ∈ (active \ marked).powerset) :
      (u ∪ t) ∩ marked = t ∧ (u ∪ t) \ marked = u := by
    have dis (i : I) (hi : i ∈ u) := (mem_sdiff.mp (mem_powerset.mp hu hi)).2
    constructor
    · ext i
      simp only [mem_inter, mem_union]
      exact ⟨fun h => h.1.resolve_left (fun q => dis i q h.2),
        fun q => ⟨Or.inr q,tm q⟩⟩
    · ext i
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_right (fun q => h.2 (tm q)),
        fun q => ⟨Or.inl q, dis i q⟩⟩
  refine sum_bij' (fun s _ => s \ marked) (fun u _ => u ∪ t) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact mem_powerset.mpr fun i hi => mem_sdiff.mpr
      ⟨mem_powerset.mp (mem_filter.mp hs).1 (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩
  · intro u hu
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, (parts u hu).1⟩
    exact union_subset ((mem_powerset.mp hu).trans sdiff_subset) (tm.trans sub)
  · intro s hs
    rw [←(mem_filter.mp hs).2, sdiff_union_inter]
  · exact fun u hu => (parts u hu).2
  · intro s hs
    rw [(mem_filter.mp hs).2]

#print axioms thinMarked
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
