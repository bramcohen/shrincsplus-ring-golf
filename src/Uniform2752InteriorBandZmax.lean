import Uniform2752InteriorBandRates
import Mathlib

/-! A slot shares its largest selection allowance in each
coordinate across the eight incoming flags. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

def merge (u v : List ℕ) := (u.zip v).map fun p => max p.1 p.2

theorem merge_spec {u v : List ℕ} (hu : u.length = 10) (hv : v.length = 10) :
    (merge u v).length = 10 ∧ ∀ i, u.getD i 0 ≤ (merge u v).getD i 0 ∧
      v.getD i 0 ≤ (merge u v).getD i 0 := by
  have h : (merge u v).length = 10 := by simp [merge,hu,hv]
  refine ⟨h,fun i => ?_⟩
  by_cases hi : i < 10
  · rw [List.getD_eq_getElem u _ (by omega),List.getD_eq_getElem v _ (by omega),
      List.getD_eq_getElem (merge u v) _ (by omega)]
    unfold merge
    rw [List.getElem_map,List.getElem_zip]
    exact ⟨le_max_left _ _,le_max_right _ _⟩
  simp [List.getD,List.getElem?_eq_none (show u.length ≤ i by omega),
    List.getElem?_eq_none (show v.length ≤ i by omega)]

private theorem scan (u : List ℕ) (vs : List (List ℕ)) (hu : u.length = 10)
    (ok : ∀ v ∈ vs, v.length = 10) :
    (vs.foldl merge u).length = 10 ∧
      ∀ v ∈ u :: vs, ∀ i, v.getD i 0 ≤ (vs.foldl merge u).getD i 0 := by
  induction vs generalizing u with
  | nil => simp [hu]
  | cons v vs ih =>
    obtain ⟨h,up⟩ := merge_spec hu (ok v (by simp))
    obtain ⟨e,le⟩ := ih _ h (fun w hw => ok w (by simp [hw]))
    rw [List.foldl_cons]
    refine ⟨e,fun w hw i => ?_⟩
    have m := le _ (List.mem_cons_self ..) i
    rcases List.mem_cons.mp hw with rfl|hw
    · exact (up i).1.trans m
    rcases List.mem_cons.mp hw with rfl|hw
    · exact (up i).2.trans m
    exact le w (List.mem_cons_of_mem _ hw) i

theorem zmax_spec (vs : List (List ℕ)) (ok : ∀ v ∈ vs, v.length = 10) :
    (zmax vs).length = 10 ∧ ∀ v ∈ vs, ∀ i, v.getD i 0 ≤ (zmax vs).getD i 0 := by
  cases vs with
  | nil => simp [zmax,zero10]
  | cons u vs => exact scan u vs (ok u (by simp)) (fun v hv => ok v (by simp [hv]))

#print axioms zmax_spec
end Uniform2752InteriorBandRates
