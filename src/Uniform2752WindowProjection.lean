import Uniform2752WindowProduct

/-! Exact projection of finite histories to common window states. -/
namespace Uniform2754.BlockFold.WindowProduct

open Finset
set_option autoImplicit false
variable {H S A C B : Type} [Fintype H] [Fintype S] [DecidableEq S]
  [Fintype A] [Nonempty A] [Fintype C] [Nonempty C]

def Matches (π : H → S) (M : H → A → H → ℚ) (N : S → C → S → ℚ) : Prop :=
  ∀ x, (∀ a, ∃ c, pushWt univ π (M x a) = N (π x) c) ∧
       (∀ c, ∃ a, pushWt univ π (M x a) = N (π x) c)

theorem project_row (π : H → S) (w : H → ℚ) (V : Vec S ℚ) :
    (∑ x, w x * V (π x)) = ∑ s, pushWt univ π w s * V s := by
  unfold pushWt
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := (univ : Finset S))
    (fun i _ => Finset.mem_univ (π i))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

theorem project_best (π : H → S) {M : H → A → H → ℚ} {N : S → C → S → ℚ}
    (h : Matches π M N) (V : Vec S ℚ) :
    best M (V ∘ π) = best N V ∘ π := by
  funext x
  change best M (V ∘ π) x = best N V (π x)
  have same (a : A) (c : C) (eq : pushWt univ π (M x a) = N (π x) c) :
      rowValue M (V ∘ π) x a = rowValue N V (π x) c := by
    unfold rowValue
    simp only [Function.comp_apply]
    rw [project_row π (M x a) V, eq]
  apply le_antisymm
  · obtain ⟨pick, e⟩ := exact_selector M (V ∘ π)
    obtain ⟨c, hc⟩ := (h x).1 (pick x)
    rw [e x, same (pick x) c hc]
    exact row_le N V (π x) c
  · obtain ⟨pick, e⟩ := exact_selector N V
    obtain ⟨a, ha⟩ := (h x).2 (pick (π x))
    rw [e (π x), ← same a (pick (π x)) ha]
    exact row_le M (V ∘ π) x a

theorem project_fold (π : H → S) (M : B → H → A → H → ℚ)
    (N : B → S → C → S → ℚ) (h : ∀ b, Matches π (M b) (N b))
    (bs : List B) (V : Vec S ℚ) :
    foldVal (fun b => best (M b)) bs (V ∘ π) =
      foldVal (fun b => best (N b)) bs V ∘ π := by
  induction bs generalizing V with
  | nil => rfl
  | cons b bs ih =>
    simp only [foldVal]
    rw [project_best π (h b) V]
    exact ih (best (N b) V)

theorem project_entry (π : H → S) (M : B → H → A → H → ℚ)
    (N : B → S → C → S → ℚ) (h : ∀ b, Matches π (M b) (N b))
    (bs : List B) (V : Vec S ℚ) (start : Finset H) (w : H → ℚ) :
    EntryMix start w (foldVal (fun b => best (M b)) bs (V ∘ π)) =
      EntryMixVia start π w (foldVal (fun b => best (N b)) bs V) := by
  rw [project_fold π M N h bs V]
  rfl

#print axioms project_row
#print axioms project_best
#print axioms project_fold
#print axioms project_entry

end Uniform2754.BlockFold.WindowProduct
