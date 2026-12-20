import Mathlib.Tactic.Tauto
import Uniform2754LatePrefixRegistry

/-! A new direct send uses one previously unmarked lane. A pending
lane joining without a send adds no mark. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {I : Type} [DecidableEq I] {K : Finset I} {μ : I → ℕ} {m : Marks}
variable {i : I} {b : ℕ}

theorem Registry.grow (h : Registry K μ m) (clear : μ i = 0) :
    Registry (insert i K) μ m := by
  obtain ⟨a,r,h⟩ := h
  refine ⟨a,r,h.left,h.right,h.distinct,h.retired,?_,?_,h.absent,h.marked⟩
  · exact fun j hj => mem_insert_of_mem (h.inside j hj)
  · intro j hj e
    rcases mem_insert.mp e with rfl|mem
    · exact h.marked j (List.mem_append.mpr (.inr hj)) clear
    · exact h.outside j hj mem

theorem Registry.send (h : Registry K μ m) (off : i ∉ K) (clear : μ i = 0)
    (nz : b ≠ 0) (k : ℕ) :
    Registry (insert i K) (Function.update μ i b) (m.update k b .join) ∧
    Registry K (Function.update μ i b) (m.update k b .leave) := by
  obtain ⟨a,r,h⟩ := h
  have absent : i ∉ a ++ r := fun e => h.marked _ e clear
  obtain ⟨na,nr⟩ := not_or.mp (mt List.mem_append.mpr absent)
  have mapped (l : List I) (no : i ∉ l) :
      l.map (Function.update μ i b) = l.map μ := by
    apply List.map_congr_left
    intro j hj
    have e : j ≠ i := fun eq => no (eq ▸ hj)
    rw [Function.update_of_ne e]
  have positive (j : I) (hj : j = i ∨ j ∈ a ++ r) :
      Function.update μ i b j ≠ 0 := by
    by_cases eq : j = i
    · simpa [eq] using nz
    rw [Function.update_of_ne eq]
    exact h.marked j (hj.resolve_left eq)
  constructor
  · refine ⟨i :: a,r,?_,?_,List.nodup_cons.mpr ⟨na,h.distinct⟩,h.retired,?_,?_,?_,?_⟩
    · simp only [Marks.update,h.left,List.map_cons,Function.update_self,mapped a na]
    · exact h.right.trans (mapped r nr).symm
    · intro j hj
      exact mem_insert.mpr ((List.mem_cons.mp hj).imp_right (h.inside j))
    · intro j hj e
      rcases mem_insert.mp e with eq|mem
      · exact nr (eq ▸ hj)
      · exact h.outside j hj mem
    · intro j hj hr
      obtain ⟨e,no⟩ := not_or.mp (mt List.mem_cons.mpr hj)
      rw [Function.update_of_ne e,h.absent j no hr]
    · exact fun j hj => positive j (List.mem_cons.mp hj)
  · refine ⟨a,i :: r,?_,?_,h.distinct,List.nodup_cons.mpr ⟨nr,h.retired⟩,h.inside,?_,?_,?_⟩
    · exact h.left.trans (mapped a na).symm
    · simp only [Marks.update,h.right,List.map_cons,Function.update_self,mapped r nr]
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|mem
      · exact off
      · exact h.outside j mem
    · intro j ha hj
      obtain ⟨e,no⟩ := not_or.mp (mt List.mem_cons.mpr hj)
      rw [Function.update_of_ne e,h.absent j ha no]
    · intro j hj
      apply positive
      simp only [List.mem_append,List.mem_cons] at hj ⊢
      tauto

#print axioms Registry.send
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
