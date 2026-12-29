import Uniform2752InteriorBandReduced

/-! Sum independently over the direct choices once the remaining
assignments are fixed. Option.none is forced off the chosen set. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

variable {a d : ι → ℚ} {m K : Finset ι}

def options (m K : Finset ι) (y : ι) : Finset (Option ι) :=
  if y ∈ K then m.image some else {none}

def choices (m K : Finset ι) := Fintype.piFinset (options m K)

theorem choices_bound (h : M.Hyp H P) (a1 : ∀ x, 1 ≤ a x)
    (cap : ∀ y ∈ K, ∑ x ∈ m, M.reduced a y (some x) ≤ d y) :
    ∑ g ∈ choices m K, (∏ y ∈ K, M.reduced a y (g y)) ≤ ∏ y ∈ K, d y := by
  let f (y : ι) (o : Option ι) := if y ∈ K then M.reduced a y o else 1
  have eq (g : ι → Option ι) : (∏ y ∈ K, M.reduced a y (g y)) = ∏ y, f y (g y) := by
    simp only [f,prod_ite_mem,univ_inter]
  simp_rw [eq]
  unfold choices
  rw [← prod_univ_sum]
  have atY (y : ι) : ∑ o ∈ options m K y, f y o =
      if y ∈ K then ∑ x ∈ m, M.reduced a y (some x) else 1 := by
    by_cases hy : y ∈ K
    · simp only [options,f,if_pos hy]
      rw [sum_image (fun _ _ _ _ e => Option.some_injective _ e)]
    simp [options,f,hy]
  simp_rw [atY]
  rw [prod_ite_mem,univ_inter]
  exact prod_le_prod (fun y _ => sum_nonneg fun x _ => reduced_nonneg h a1 y _) cap

#print axioms choices_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
