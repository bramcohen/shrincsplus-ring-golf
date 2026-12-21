import Uniform2754IncompleteSideSweep

namespace Uniform2754.SideEval.Wide
variable {α β : Type} (key : α → Nat) (f : α → Nat)

def total (xs : List α) := (xs.map f).sum

theorem totalExcept (xs : List α) (b : Nat) :
    total f (xs.filter fun u => key u != b) ≤ total f xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons u xs ih =>
    simp only [total,List.filter_cons,List.map_cons,List.sum_cons] at ih ⊢
    split
    · simp only [List.map_cons,List.sum_cons]
      omega
    omega

theorem removeOne (xs : List α) (u : α) (hu : u ∈ xs) :
    f u + total f (xs.filter fun v => key v != key u) ≤ total f xs := by
  induction xs with
  | nil => simp at hu
  | cons v xs ih =>
    rcases List.mem_cons.mp hu with rfl | hu
    · simp only [List.filter_cons,bne_self_eq_false, Bool.false_eq_true,if_false]
      exact Nat.add_le_add_left (totalExcept key f _ _) _
    have h := ih hu
    simp only [total,List.filter_cons,List.map_cons,List.sum_cons] at h ⊢
    split
    · simp only [List.map_cons,List.sum_cons]
      omega
    omega

theorem dominated (other : β → Nat) (g : β → Nat) (xs : List α) (ys : List β)
    (unique : (xs.map key).Nodup)
    (link : ∀ u ∈ xs, 0 < f u → ∃ v ∈ ys, other v = key u ∧ f u ≤ g v) :
    total f xs ≤ total g ys := by
  induction xs generalizing ys with
  | nil => simp [total]
  | cons u xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    change f u + total f xs ≤ _
    by_cases e : f u = 0
    · rw [e,Nat.zero_add]
      exact ih ys tail fun z hz => link z (List.mem_cons_of_mem _ hz)
    obtain ⟨v,hv,eq,le⟩ := link u (by simp) (by omega)
    refine Nat.le_trans (Nat.add_le_add le (ih _ tail ?_)) (removeOne other g ys v hv)
    intro z hz pos
    obtain ⟨y,hy,eq',le'⟩ := link z (List.mem_cons_of_mem _ hz) pos
    have ne : key z ≠ key u := fun h => fresh (List.mem_map.mpr ⟨z,hz,h⟩)
    exact ⟨y,List.mem_filter.mpr ⟨hy,by simp [eq,eq',ne]⟩,eq',le'⟩

#print axioms dominated
end Uniform2754.SideEval.Wide
