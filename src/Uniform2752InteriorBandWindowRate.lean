import Uniform2752InteriorBandCertRate

/-! Slot maxima bound every covered date, including dates near the last slot. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

private theorem fold_max (l : List ℕ) (a : ℕ) :
    a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    obtain ⟨h,hs⟩ := ih (max a b)
    rw [List.foldl_cons]
    refine ⟨(le_max_left _ _).trans h,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|m
    · exact (le_max_right _ _).trans h
    exact hs _ m

theorem le_vmax {v : List ℕ} {x : ℕ} (h : x ∈ v) : x ≤ vmax v :=
  (fold_max v 0).2 _ h

theorem get_le_vmax (v : List ℕ) (i : ℕ) : v.getD i 0 ≤ vmax v := by
  by_cases h : i < v.length
  · rw [List.getD_eq_getElem _ _ h]
    exact le_vmax (List.getElem_mem h)
  simp [List.getD,List.getElem?_eq_none (le_of_not_gt h)]

variable (K : Consts) (I : Inputs) (sel : List (List ℕ)) (t f : ℕ)

theorem window_at (i : ℕ) (h : i < (if t < I.j then t+2 else min 46 (t+10)) - t) :
    (window K I sel t f).getD i 0 = site K I sel (t+i) (t/4) f false :=
  lookup_range 0 (fun k => site K I sel (t+k) (t/4) f false) h

theorem site_le (i : ℕ) (h : i < (if t < I.j then t+2 else min 46 (t+10)) - t) :
    site K I sel (t+i) (t/4) f false ≤ vmax (window K I sel t f) := by
  rw [← window_at K I sel t f i h]
  exact get_le_vmax _ _

#print axioms site_le
end Uniform2752InteriorBandRates
