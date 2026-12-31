import Uniform2754BlockFoldGeneric

/-! Compute local window rows before taking the maximum at each entry. -/
namespace Uniform2754.BlockFold.WindowProduct

open Finset
set_option autoImplicit false
variable {S A B : Type} [Fintype S] [Fintype A] [Nonempty A]

def rowValue (M : S → A → S → ℚ) (V : Vec S ℚ) (s : S) (a : A) : ℚ :=
  ∑ t, M s a t * V t

def best (M : S → A → S → ℚ) : Kernel S ℚ :=
  fun V s => univ.sup' univ_nonempty (rowValue M V s)

theorem exact_selector (M : S → A → S → ℚ) (V : Vec S ℚ) :
    ∃ pick : S → A, ∀ s, best M V s = rowValue M V s (pick s) := by
  have h : ∀ s, ∃ a, best M V s = rowValue M V s a := by
    intro s
    obtain ⟨a, _, e⟩ := exists_mem_eq_sup' (show (univ : Finset A).Nonempty from univ_nonempty) (rowValue M V s)
    exact ⟨a, e⟩
  exact Classical.axiomOfChoice h

theorem row_le (M : S → A → S → ℚ) (V : Vec S ℚ) (s : S) (a : A) :
    rowValue M V s a ≤ best M V s :=
  le_sup' (rowValue M V s) (mem_univ a)

theorem best_mono (M : S → A → S → ℚ) (nn : ∀ s a t, 0 ≤ M s a t) :
    Mono (best M) := by
  intro F G h s
  obtain ⟨pick, e⟩ := exact_selector M F
  rw [e s]
  refine le_trans ?_ (row_le M G s (pick s))
  unfold rowValue
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (nn s (pick s) t)

theorem step_iff (M : B → S → A → S → ℚ) (b : B) (F G : Vec S ℚ) :
    Step (fun j => best (M j)) b F G ↔
      ∀ s a, rowValue (M b) F s a ≤ G s := by
  constructor
  · exact fun h s a => (row_le (M b) F s a).trans (h s)
  · intro h s
    obtain ⟨pick, e⟩ := exact_selector (M b) F
    exact (e s).trans_le (h s (pick s))

def selected (M : B → S → A → S → ℚ) (label : B × (S → A)) : Kernel S ℚ :=
  fun V s => rowValue (M label.1) V s (label.2 s)

/-- Selectors can depend on the current continuation. The label order is preserved. -/
theorem fold_selected (M : B → S → A → S → ℚ) (bs : List B) (V : Vec S ℚ) :
    ∃ path : List (B × (S → A)), path.map Prod.fst = bs ∧
      foldVal (selected M) path V = foldVal (fun b => best (M b)) bs V := by
  induction bs generalizing V with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons b bs ih =>
    obtain ⟨pick, he⟩ := exact_selector (M b) V
    obtain ⟨tail, labels, values⟩ := ih (best (M b) V)
    refine ⟨(b, pick) :: tail, ?_, ?_⟩
    · simp only [List.map_cons, labels]
    · have h : selected M (b, pick) V = best (M b) V := funext fun s => (he s).symm
      simp only [foldVal, h, values]

#print axioms exact_selector
#print axioms row_le
#print axioms best_mono
#print axioms step_iff
#print axioms fold_selected

end Uniform2754.BlockFold.WindowProduct
