import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort

/-! Move fresh participants to a common set of labels in sorted order.
Labels outside the two sets, in particular the centered labels, stay fixed. -/
namespace Uniform2754.CarrierRelabel
open Finset
variable {α : Type*} [DecidableEq α]

theorem move (xs ys : List α) (hx : xs.Nodup) (hy : ys.Nodup)
    (len : xs.length = ys.length) :
    ∃ e : Equiv.Perm α, xs.map e = ys ∧ ∀ i, i ∉ xs → i ∉ ys → e i = i := by
  cases xs with
  | nil =>
    have : ys = [] := by simpa using len.symm
    subst ys
    exact ⟨Equiv.refl _,rfl,fun _ _ _ => rfl⟩
  | cons x xs =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      let s := Equiv.swap x y
      have sy : s x = y := Equiv.swap_apply_left _ _
      obtain ⟨nx,hx⟩ := List.nodup_cons.mp hx
      obtain ⟨ny,hy⟩ := List.nodup_cons.mp hy
      have ns : y ∉ xs.map s := by
        intro h
        obtain ⟨a,ha,e⟩ := List.mem_map.mp h
        exact nx (s.injective (e.trans sy.symm) ▸ ha)
      have smaller := List.Nodup.map s.injective hx
      have short : (xs.map s).length = ys.length := by simpa using len
      obtain ⟨p,ep,fp⟩ := move (xs.map s) ys smaller hy short
      refine ⟨s.trans p,?_,?_⟩
      · rw [List.map_cons,Equiv.trans_apply,sy,fp y ns ny,← ep,List.map_map]
        rfl
      intro i hi hj
      simp only [List.mem_cons,not_or] at hi hj
      have fi : s i = i := Equiv.swap_apply_of_ne_of_ne hi.1 hj.1
      rw [Equiv.trans_apply,fi]
      apply fp i _ hj.2
      intro h
      obtain ⟨a,ha,e⟩ := List.mem_map.mp h
      exact hi.2 (s.injective (e.trans fi.symm) ▸ ha)
termination_by xs.length
decreasing_by subst_vars; simp

theorem ordered {n : ℕ} {A B K : Finset (Fin n)} (len : A.card = B.card)
    (ha : Disjoint K A) (hb : Disjoint K B) :
    ∃ e : Equiv.Perm (Fin n), (A.sort (· ≤ ·)).map e = B.sort (· ≤ ·) ∧
      (∀ i, e i ∈ B ↔ i ∈ A) ∧ ∀ i ∈ K, e i = i := by
  obtain ⟨e,h,f⟩ := move _ _ (A.sort_nodup (· ≤ ·)) (B.sort_nodup (· ≤ ·)) (by simpa using len)
  refine ⟨e,h,?_,fun i hi => f i (by simpa using disjoint_left.mp ha hi)
    (by simpa using disjoint_left.mp hb hi)⟩
  intro i
  have eq := List.mem_map_of_injective e.injective (a:=i) (l:=A.sort (· ≤ ·))
  rw [h] at eq
  simpa using eq

#print axioms ordered
end Uniform2754.CarrierRelabel
