import Uniform2752InteriorBandLagRows

/-! Before the first root every flag has zero marker allowance.
The coordinatewise maximum preserves these zeros. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

def blank (i : ℕ) (u : List ℕ) := u.length = 10 ∧ u.getD i 0 = 0

theorem blank_merge {i : ℕ} {u v : List ℕ} (hu : blank i u) (hv : blank i v) :
    blank i (merge u v) := by
  have len := (merge_spec hu.1 hv.1).1
  refine ⟨len,?_⟩
  by_cases lt : i < 10
  · have a := hu.2
    have b := hv.2
    rw [List.getD_eq_getElem _ _ (hu.1.symm ▸ lt)] at a
    rw [List.getD_eq_getElem _ _ (hv.1.symm ▸ lt)] at b
    rw [List.getD_eq_getElem _ _ (by omega)]
    unfold merge
    rw [List.getElem_map,List.getElem_zip]
    simp [a,b]
  simp [List.getD,List.getElem?_eq_none (show (merge u v).length ≤ i by omega)]

theorem blank_max {i : ℕ} (vs : List (List ℕ)) (all : ∀ v ∈ vs, blank i v) :
    blank i (zmax vs) := by
  have aux (xs : List (List ℕ)) (u : List ℕ) (ok : blank i u)
      (h : ∀ v ∈ xs, blank i v) : blank i (xs.foldl merge u) := by
    induction xs generalizing u with
    | nil => exact ok
    | cons v xs ih =>
      exact ih (merge u v) (blank_merge ok (h v (by simp))) (fun x hx => h x (by simp [hx]))
  cases vs with
  | nil =>
    refine ⟨rfl,?_⟩
    simp only [zmax,zero10,List.getD,List.getElem?_replicate]
    split <;> rfl
  | cons v vs =>
    exact aux vs v (all v (by simp)) (fun x hx => all x (by simp [hx]))

theorem Cert.pre_zero {K : Consts} {P : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {v : List (List ℕ)} (h : Cert K P I v) {t : ℕ} (ht : t < 36) (pre : t < I.j)
    (i : Fin 8) : (v.getD t zero10).getD (2+i.val) 0 = 0 := by
  rw [h.2 t ht,per_map,List.map_map]
  refine (blank_max (i := 2+i.val) _ ?_).2
  intro u hu
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hu
  simp only [Function.comp_apply,entry,if_neg pre.ne,if_pos pre,firstTwo]
  split_ifs <;> fin_cases i <;> exact ⟨rfl,rfl⟩

#print axioms Cert.pre_zero
end Uniform2752InteriorBandRates
