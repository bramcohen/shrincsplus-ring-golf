import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Bitwise

/-! Convert the 16 four-date masks to the subsets used by inclusion-exclusion. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset

def dates (d : ℕ) := (univ : Finset (Fin 4)).filter fun i => d.testBit i.val

@[simp] theorem mem_dates (d : ℕ) (i : Fin 4) : i ∈ dates d ↔ d.testBit i.val := by
  simp [dates]

theorem dates_and (m d : ℕ) : dates (m &&& d) = dates m ∩ dates d := by
  ext i
  simp [Nat.testBit_and]

theorem dates_or (m d : ℕ) : dates (m ||| d) = dates m ∪ dates d := by
  ext i
  simp [Nat.testBit_or]

theorem dates_zero : dates 0 = ∅ := by decide +kernel

theorem dates_inj : Function.Injective (fun d : Fin 16 => dates d.val) := by
  have h : ∀ a b : Fin 16, dates a.val = dates b.val → a = b := by decide +kernel
  exact fun _ _ => h _ _

theorem dates_onto : Function.Surjective (fun d : Fin 16 => dates d.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨dates_inj, by simp [Fintype.card_finset]⟩ |>.surjective

theorem subset_bits (d : Fin 16) (m f : ℕ) :
    (d.val &&& m = d.val ∧ d.val &&& f = 0) ↔ dates d.val ⊆ dates m \ dates f := by
  have lt (v : ℕ) : d.val &&& v < 16 := lt_of_le_of_lt Nat.and_le_left d.isLt
  have eq (v : ℕ) (u : Fin 16) : d.val &&& v = u.val ↔ dates (d.val &&& v) = dates u.val :=
    ⟨congrArg dates, fun e => congrArg Fin.val (@dates_inj ⟨_,lt v⟩ u e)⟩
  have zero : (d.val &&& f = 0) ↔ dates (d.val &&& f) = dates 0 := eq f 0
  rw [eq m d, zero, dates_and, dates_and, dates_zero]
  simp only [Finset.inter_eq_left, ←Finset.disjoint_iff_inter_eq_empty, Finset.subset_sdiff]

theorem count_bits (d : ℕ) :
    ((List.range 4).filter (fun i => d.testBit i)).length = (dates d).card := by
  rw [←List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  symm
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr i.isLt,(mem_dates _ _).mp hi⟩)
  · exact fun _ _ _ _ e => Fin.ext e
  · intro i hi
    obtain ⟨lt,h⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    exact ⟨⟨i,List.mem_range.mp lt⟩,(mem_dates _ _).mpr h,rfl⟩

theorem sum_subsets {M : Type} [AddCommMonoid M] (m f : ℕ) (g : Finset (Fin 4) → M) :
    (((List.range 16).filter (fun d => (d &&& m) == d && (d &&& f) == 0)).map
      (fun d => g (dates d))).sum =
    ∑ D ∈ (dates m \ dates f).powerset, g D := by
  rw [←List.sum_toFinset _ (List.nodup_range.filter _)]
  simp only [List.toFinset_filter, Bool.and_eq_true, beq_iff_eq]
  refine sum_bij (fun d _ => dates d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    obtain ⟨lt,h⟩ := mem_filter.mp hd
    exact mem_powerset.mpr ((subset_bits ⟨d,List.mem_range.mp (List.mem_toFinset.mp lt)⟩ m f).mp h)
  · intro d hd e he h
    exact congrArg Fin.val (@dates_inj
      ⟨d,List.mem_range.mp (List.mem_toFinset.mp (mem_filter.mp hd).1)⟩
      ⟨e,List.mem_range.mp (List.mem_toFinset.mp (mem_filter.mp he).1)⟩ h)
  · intro D hD
    obtain ⟨d,rfl⟩ := dates_onto D
    exact ⟨d.val,mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_range.mpr d.isLt),
      (subset_bits d m f).mpr (mem_powerset.mp hD)⟩,rfl⟩

#print axioms sum_subsets
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
