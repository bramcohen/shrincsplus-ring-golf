import RootIntegrationTrim
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Sixteen
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootBudget RootIndividual
open _root_.Short2755.Primary.Grid.Join.Measure
open Terminal
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

variable (i : Fin 31) (b : Fin (load i) → Front)
def mass := ∑ j, mom i b j 1
def t (j : Fin 512) := tilt (mom i b j 1) (mom i b j 2)
def retained (j : Fin 512) := t i b j * mom i b j 1
def charge16 :=
  let r := ∑ j, retained i b j
  let s := (∑ j, (t i b j)^2 * mom i b j 2) + r^2 - ∑ j, (retained i b j)^2
  mass i b - r + best r s

theorem one (j : Fin 512) : umean (split i).A (f i b j) = mom i b j 1 := by
  simpa only [pow_one] using rawMoment i b j 1 (by decide)

theorem atMean :
    umean (split i).A (fun a => Rare.trimmed i 17 (tape i b a)) = mass i b := by
  simp_rw [show ∀ a : (split i).A, Rare.trimmed i 17 (tape i b a) = ∑ j, f i b j a from fun a => decompose i b a,umean_sum,one]
  rfl

theorem atCost :
    umean (split i).A (fun a => price (Rare.trimmed i 17 (tape i b a))) ≤ charge16 i b := by
  simp_rw [show ∀ a : (split i).A, Rare.trimmed i 17 (tape i b a) = ∑ j, f i b j a from fun a => decompose i b a]
  have pos (j : Fin 512) : 0 ≤ mom i b j 1 := (one i b j) ▸ umean_nonneg (nonneg i b j)
  have sq (j : Fin 512) : 0 ≤ mom i b j 2 := by
    rw [← rawMoment i b j 2 (by decide)]
    exact umean_nonneg fun x => sq_nonneg _
  have ht (j : Fin 512) : 0 ≤ t i b j := by
    have := (repricing .equal).1
    have := pos j
    have := sq j
    unfold t tilt
    split <;> positivity
  let g := fun j a => t i b j * f i b j a
  have joint : ∀ j k, j ≠ k → umean (split i).A (fun a => g j a * g k a) ≤ mu g j * mu g k :=
    fun j k h => (Terminal.joint i b j k h (fun x => t i b j * keep i b j x)
      (fun x => t i b k * keep i b k x)).le
  apply (pooled univ (f i b) g (fun j a => mul_nonneg (ht j) (nonneg i b j a))
    (fun j a => mul_le_of_le_one_left (nonneg i b j a) (admissible _ _ (pos j))) joint).trans
  have mg (j : Fin 512) : mu g j = retained i b j := by
    unfold mu retained
    simp only [g,umean_mul_left,one]
  have sg (j : Fin 512) : umean (split i).A (fun a => (g j a)^2) = (t i b j)^2 * mom i b j 2 := by
    simp only [g,mul_pow,umean_mul_left,rawMoment i b j 2 (by decide)]
  unfold RootIndividual.adjusted RootIndividual.second RootIndividual.first charge16 mass
  simp only [mg,sg,show ∀ j, mu (f i b) j = mom i b j 1 from one i b,le_refl]

def avg (g : (i : Fin 31) → (Fin (load i) → Front) → ℚ) (w : Row) :=
  ∑ i, Cells.weight w i * umean (Fin (load i) → Front) (g i)

theorem rows (w : Row) (hw : w ∈ tightTable) :
    total w id ≤ avg mass w + 1/10000000 * (part true w).m ∧
    total w price ≤ avg charge16 w + 1/10000000 * (part true w).m := by
  obtain ⟨m,c⟩ := Rare.truncate17 w hw
  constructor
  · apply m.trans
    apply add_le_add _ le_rfl
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (Cells.nonneg w i)
    rw [← umean_equiv (split i).unpack.symm,umean_prod]
    apply umean_mono
    intro b
    exact (atMean i b).le
  · apply c.trans
    apply add_le_add _ le_rfl
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (Cells.nonneg w i)
    rw [← umean_equiv (split i).unpack.symm,umean_prod]
    apply umean_mono
    intro b
    exact atCost i b
#print axioms rows
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Sixteen
